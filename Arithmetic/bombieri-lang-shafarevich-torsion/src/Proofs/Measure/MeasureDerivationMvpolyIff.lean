import Proofs.Measure.MeasureIntegralIntermediateField2
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology aux_sym_4033 MeasureTheory Matrix
open Filter hiding map
open scoped InnerProductSpace
namespace aux_sym_7646.AuxNs3609
variable {k A J J' : Type} [Field k] [CommRing A] {σ : AuxNs38} {p q N : ℕ}

theorem aux_sym_7477 (G : J → aux_sym_123 N A) (φ : A →+* ℂ) (x : Fin N → ℂ) : aux_sym_7508 (gen G) φ x ↔ x ∈ aux_decl_194 (aux_sym_10091 φ G) :=
  and_congr_right fun _ => ⟨fun h j => (eval_map φ x (G j)).trans (h _ (Ideal.subset_span ⟨j, rfl⟩)), fun h _ m =>
    (Ideal.span_le (I := RingHom.ker (eval₂Hom φ x))).2 (by
      rintro _ ⟨j, rfl⟩
      exact (eval_map φ x (G j)).symm.trans (h j)) m⟩

theorem mvpoly_eval_iff_lem_4 {G : J → aux_sym_123 N A} {φ : A →+* ℂ} {x : Fin N → ℂ} (h : aux_sym_7508 (gen G) φ x) (w : Fin N → ℂ) :
    w ∈ aux_decl_207 (gen G) φ x ↔ ∀ j, ∑ i, eval₂ φ x (pderiv i (G j)) * w i = 0 := by
  refine ⟨fun e j => e _ (Ideal.subset_span ⟨j, rfl⟩), fun e f m => ?_⟩
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨j, rfl⟩ := m
    exact e j
  | zero => simp
  | add f g _ _ a b => simp only [map_add, eval₂_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
  | smul c f m a =>
    simp only [smul_eq_mul, pderiv_mul, eval₂_add, eval₂_mul, h.2 f m, mul_zero, zero_add, mul_assoc, ← Finset.mul_sum, a]

theorem aux_lem_22044 {G : J → aux_sym_123 N A} {φ : A →+* ℂ} {x : Fin N → ℂ} (h : aux_sym_7508 (gen G) φ x) (w : Fin N → ℂ) :
    w ∈ aux_decl_207 (gen (aux_sym_10091 φ G)) (RingHom.id ℂ) x ↔ w ∈ aux_decl_207 (gen G) φ x := by
  have h1 := (aux_sym_7477 G φ x).1 h
  rw [mvpoly_eval_iff_lem_4 h, mvpoly_eval_iff_lem_4 ((aux_sym_7477 (aux_sym_10091 φ G) (RingHom.id ℂ) x).2 ⟨h1.1, fun j => by rw [aux_sym_10091, MvPolynomial.map_id]; exact h1.2 j⟩)]
  simp only [aux_sym_10091, pderiv_map, eval₂_map, RingHom.id_comp]

theorem aux_eq_lem_6248 (P : AuxNs4935 σ A) (φ : A →+* ℂ) (β : Fin σ.q) (x : Fin σ.N' → ℂ) (i : Fin σ.r) :
    (P.aux_sym_10091 φ).aux_sym_283 (RingHom.id ℂ) β x i = P.aux_sym_283 φ β x i := by
  ext j
  simp only [AuxNs4935.aux_sym_283, AuxNs4935.aux_sym_10091, eval₂_map, RingHom.id_comp]

theorem aux_eq_lem_436 (P : AuxNs4935 σ A) (φ : A →+* ℂ) (β : Fin σ.q) (x : Fin σ.N' → ℂ) (w) :
    (P.aux_sym_10091 φ).aux_sym_198 (RingHom.id ℂ) β x w = P.aux_sym_198 φ β x w := by
  simp only [AuxNs4935.aux_sym_198, AuxNs4935.aux_sym_10091, pderiv_map, eval₂_sub, eval₂_mul, eval₂_map, RingHom.id_comp]

variable [Algebra k ℂ] [Algebra k A] [Fintype J] [Fintype J'] {u u' : ℕ} {θ : aux_sym_318 σ.N' J'} {ϑ : complexDef_8 σ J'}
  {ν : (J' → aux_sym_7951 σ.N') → AuxNs4935 σ ℂ → ℝ} {G : J → aux_sym_123 σ.N A} {G' : J' → aux_sym_123 σ.N' A} {P : AuxNs4935 σ A}

def aux_sym_2765 (ϑ : complexDef_8 σ J') (δ : Fin p → Derivation k A A) (G' : J' → aux_sym_123 σ.N' A) (P : AuxNs4935 σ A) (φ : A →ₐ[k] ℂ) (j : ℕ) :
    MultilinearMap ℂ (fun _ : Fin j => Fin p → ℂ) complexDef_525 := (ϑ (aux_sym_10091 (φ : A →+* ℂ) G') (P.aux_sym_10091 (φ : A →+* ℂ)) j).compLinearMap
  fun _ => Fintype.linearCombination ℂ fun a => aux_sym_10091 (φ : A →+* ℂ) fun j => aux_decl_520 (δ a) (G' j)

omit [Fintype J'] in
theorem eq_of_derivation_alg_hom_lem_2 (δ : Fin p → Derivation k A A) (φ : A →ₐ[k] ℂ) {j : ℕ} (v : Fin j → Fin p → ℂ) :
    aux_sym_2765 ϑ δ G' P φ j v = complex_aux_5 ϑ δ G' P φ v := rfl

theorem aux_sym_8886 (co : auxDef_10510) (S : ComplexStruct5 k u u' θ ϑ ν G G' P) {U : Set (Fin q → ℂ)} {Φ : (Fin q → ℂ) → A →ₐ[k] ℂ}
    (o : IsOpen U) (aux_sym_5420 : ∀ x, AnalyticOnNhd ℂ (fun w => Φ w x) U) :
    AuxNs151 U (fun w => aux_sym_10091 (Φ w : A →+* ℂ) G) (fun w => aux_sym_10091 (Φ w : A →+* ℂ) G') (fun w => P.aux_sym_10091 (Φ w : A →+* ℂ)) ∧
      ∀ (δ : Fin p → Derivation k A A) w (j : ℕ) (v : Fin j → Fin q → ℂ) (c : Fin j → Fin p → ℂ),
        (∀ i x, fderiv ℂ (fun w' => Φ w' x) w (v i) = ∑ a, c i a * Φ w (δ a x)) →
        aux_sym_333 ϑ (fun w => aux_sym_10091 (Φ w : A →+* ℂ) G') (fun w => P.aux_sym_10091 (Φ w : A →+* ℂ)) w v = complex_aux_5 ϑ δ G' P (Φ w) c :=
  ⟨(co q k A J J' U Φ o aux_sym_5420).2 σ G G' P S.base S.top S.patch, fun δ w j v c h => congrArg
    (fun t => ϑ (aux_sym_10091 (Φ w : A →+* ℂ) G') (P.aux_sym_10091 (Φ w : A →+* ℂ)) j t) (_root_.funext fun i =>
    ((co q k A J' J' U Φ o aux_sym_5420).1 _ _ _ 0 0 G' S.top).2.2 p δ (c i) w (v i) (h i))⟩

theorem aux_sym_82 (co : auxDef_10510) (S : ComplexStruct5 k u u' θ ϑ ν G G' P) (δ : Fin p → Derivation k A A) (φ : A →ₐ[k] ℂ) :
    complex_aux_5 ϑ δ G' P φ ![] ≠ 0 := fun z => by
  obtain ⟨c, e⟩ := aux_sym_8886 (p := p) (q := 0) co S (Φ := fun _ => φ) isOpen_univ fun _ => analyticOnNhd_const
  obtain ⟨x, β, w, h1, h2, h3⟩ := S.ne φ
  exact h3 ((aux_eq_lem_436 P _ β x w).symm.trans (S.iter.ne 0 _ _ _ _ c 0 trivial ((e δ 0 0 ![] ![] fun i => i.elim0).trans z) x
    ((aux_sym_7477 G' _ x).1 h1) β w fun a => (aux_lem_22044 h1 _).2 (h2 a)))

end aux_sym_7646.AuxNs3609
