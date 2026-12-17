import Proofs.IntermediateField.IntermediateFieldMatrixDet19
import Proofs.IntermediateField.IntermediateFieldValuationPolyMem8
import Proofs.Valuation.ValuationMvpolyPoly13
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.AuxNs2729
open MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs64 aux_sym_6671.AuxNs462.T
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext

variable {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {p : ℕ} {A Δ : Subgroup T.G} {x y : T.X} {I : aux_sym_6119 m} {τ : aux_sym_2678 T} {f : T.R}
  {η : T.G} {t : ℂˣ}
theorem aux_mem_lem_769 (h : m.aux_sym_3628 V x) (a : f ∈ m.B V A) : T.ev x f ∈ V := m.aux_mem_lem_276 (T.ev x : T.R →+* ℂ) V (m.aux_mem_lem_930 h.1) (m.aux_sym_7997.1 a).2
theorem aux_sym_5619 (h : m.aux_sym_3628 V x) : ∃ P : Ideal (m.A V ⊤), P.IsPrime ∧ m.aux_sym_251 V ⊤ ≤ P ∧ ∀ a, a ∈ P ↔ V.valuation (T.ev x a.1) < 1 := by
  obtain ⟨P, a, b⟩ := aux_decl_415 ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) V fun a => m.aux_mem_lem_930 h.1 a a.2
  refine ⟨P, a, Ideal.span_le.2 fun a ⟨c, u, e⟩ => (b a).2 ?_, b⟩
  change V.valuation (T.ev x a.1) < 1
  rw [e, AlgHom.commutes]
  exact u
theorem aux_sym_2531 (h : m.aux_sym_3628 V x) (v : V.valuation t.1 = 1) : m.aux_sym_3628 V (t • x) := ⟨fun i => by
  rw [show T.ev (t • x) (m.z i) = _ from m.aux_sym_7014 i t x]
  exact mul_mem (pow_mem ((V.valuation_le_one_iff _).1 v.le) _) (h.1 i), h.2.imp fun c k => ⟨k.1, (congrArg _ (m.aux_lem_1806 c t x)).trans (by
    rw [map_mul, map_pow, v, one_pow, one_mul]; exact k.2)⟩⟩
theorem aux_sym_1032 (K : aux_sym_7328 m V Δ) (h : m.aux_sym_3628 V x) (u : η ∈ Δ) (v : V.valuation t.1 = 1) : m.aux_sym_3628 V (t • η • x) := aux_sym_2531 (((K η u).1.2 x).2 h) v
theorem aux_lem_11393 (h : AuxNs6466 V Δ x f) (u : η ∈ Δ) : AuxNs6466 V Δ x (T.ρ η f) := fun g k t v => by
  rw [aux_eq_lem_303, T.aux_sym_1126, ← mul_smul η⁻¹]; exact h _ (mul_mem (inv_mem u) k) t v
theorem aux_mem_lem_598 (G : AuxStruct77 m V p) (c : m.κ →₀ ℕ) (I : aux_sym_6119 m) : aux_sym_260 m c I ∈ m.A V ⊤ := G.2.elim fun _ ⟨_, _, h⟩ =>
  mul_mem (m.aux_mem_lem_1651 V c) (mul_mem (m.aux_mem_lem_1810 V _) (m.aux_le_lem_2611 (h.2.gen.1 I)))
theorem of_alg_hom_complex_lem_10 {σ : Type} (τ : T.R →ₐ[aux_sym_4014] MvPowerSeries σ ℂ) (h : ∀ i, aux_sym_4592 V (τ (m.z i))) (a : f ∈ m.A V ⊤) : aux_sym_4592 V (τ f) :=
  (coeff_iff_of_subring_lem (S := V.toSubring)).1 (m.aux_sym_4136 (S := (auxDef_222 σ V.toSubring).comap (τ : T.R →+* MvPowerSeries σ ℂ))
    (fun c k => show τ _ ∈ auxDef_222 σ _ from τ.commutes c ▸ mem_of_subring_lem_17 k) (fun i => show τ _ ∈ auxDef_222 σ _ from coeff_iff_of_subring_lem.2 (h i)) a)
theorem aux_sym_138 (h : m.AuxNs243 aux_sym_4014 x) (f : T.R) : T.ev x f ∈ aux_sym_4014 := by
  have a : ∀ a ∈ m.A ⊤ ⊤, T.ev x a ∈ aux_sym_4014 := m.aux_sym_4136 (S := aux_sym_4014.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ))
    (fun c _ => show T.ev x _ ∈ aux_sym_4014 from (T.ev x).commutes c ▸ c.2) h
  have : IsIntegral aux_sym_4014 (T.ev x f) := (m.aux_lem_5776 f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict aux_sym_4014 fun b => a b b.2) (T.ev x : T.R →+* ℂ) rfl
  exact mem_algebraicClosure_iff'.2 (isIntegral_trans _ this)

theorem aux_sym_192 (aux_sym_6682 : auxDef_6731) (G : AuxStruct77 m V p) (k : auxDef_1495 m V x I τ) (σ : aux_sym_2678 T) (c0 : ∀ f, constantCoeff (σ f) = T.ev x f)
    (i : ∀ b, aux_sym_4592 V (σ (m.z (I b)))) (f : T.R) : (aux_sym_4592 V (τ f) → aux_sym_4592 V (σ f)) ∧
      ((∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1) → ∀ b, V.valuation (coeff (.single b 1) (σ f)) < 1) := by
  obtain ⟨c, hc, u⟩ := k.2.1
  have z : ∀ b, constantCoeff (σ (m.z (I b)) - C (T.ev x (m.z (I b)))) = 0 := fun b => by rw [map_sub, c0, constantCoeff_C, sub_self]
  have i' : ∀ b, aux_sym_4592 V (σ (m.z (I b)) - C (T.ev x (m.z (I b)))) := fun b =>
    (coeff_iff_of_subring_lem (S := V.toSubring)).1 (sub_mem (coeff_iff_of_subring_lem.2 (i b)) (mem_of_subring_lem_17 (k.1.1 _)))
  rw [aux_sym_6682 T m V p G c hc x I τ (fun e => by simp [e] at u) k.2.2 _ σ c0 f]
  refine ⟨coeff_mem_of_subring_lem V.toSubring z i', fun h b => ?_⟩
  rw [coeff_sum_eq_lem_6 z]
  exact V.valuation.map_sum_lt one_ne_zero fun a _ => aux_lem_11712 V (h a) (i' a _)
theorem aux_sym_5205 (c0 : ∀ f, constantCoeff (τ f) = T.ev (t • x) f) : ∃ σ : aux_sym_2678 T, (∀ f, constantCoeff (σ f) = T.ev x f) ∧
    ∀ j f, T.aux_sym_235 j f → σ f = τ f * C (t⁻¹.1 ^ j) := by
  refine ⟨(Polynomial.eval₂AlgHom τ (C t⁻¹.1) fun _ => .all _ _).comp T.aux_sym_9676, fun f => ?_, fun j f h => ?_⟩
  · refine (Polynomial.hom_eval₂ (T.aux_sym_9676 f) (τ : T.R →+* AuxNs30 T ℂ) constantCoeff _).trans ?_
    rw [show constantCoeff.comp (τ : T.R →+* AuxNs30 T ℂ) = (T.ev (t • x) : T.R →+* ℂ) from RingHom.ext c0, constantCoeff_C, ring_hom_complex_eq_lem_5, inv_smul_smul]
  · change (T.aux_sym_9676 f).eval₂ (τ : T.R →+* AuxNs30 T ℂ) _ = _
    rw [aux_eq_lem_15515 h, Polynomial.eval₂_monomial, map_pow]; rfl
theorem aux_sym_79 (G : AuxStruct77 m V p) (a : f ∈ m.B V ⊥) {L : Type} [Field L] (ψ : T.R →+* L) (O : ValuationSubring L) (hA : ψ f ∈ O)
    (hs : ∀ a ∈ m.aux_sym_251 V ⊤, O.valuation (ψ a.1) < 1) (h : ∀ b : m.A V ⊤, (∀ (L : Type) [Field L] (ψ : T.R →+* L) (O : ValuationSubring L),
      (∀ g ∈ m.Γ, O.valuation (ψ (T.ρ g f)) < 1) → O.valuation (ψ b.1) < 1) → b ∈ m.aux_sym_251 V ⊤) : O.valuation (ψ f) < 1 := by
  obtain ⟨_, _, _, _, -, G⟩ := G
  obtain ⟨w, u⟩ := G.aux_sym_3533
  obtain ⟨ι, _, g, ⟨i, e⟩, k⟩ := m.norm (Polynomial.X - Polynomial.C f)
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at e k
  refine lt_of_poly_coeff_lem ψ O (Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C ((T.ρ (g i) : T.R →+* T.R) f)) ?_ hA
    fun n l => hs ⟨_, G.aux_sym_208 u (k n) (poly_coeff_mem_of_subring_lem_5 (w.toSubring.comap T.ι) (fun i => u.int (m.aux_lem_26099 (g i).2 (m.aux_sym_7997.1 a).2)) n)⟩
      (h _ fun L _ ψ O s => poly_coeff_lt_of_card_lem ψ O (fun i => s _ (g i).2) (by simpa using l))
  rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [e]; simp)]

end aux_sym_6671.aux_sym_3000.AuxNs2729
