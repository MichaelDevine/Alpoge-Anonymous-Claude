import Proofs.NumberField.NumberFieldMvpolyIdeal3
import Proofs.Derivation.DerivationMvpolyMatrixMem5
set_option autoImplicit false

namespace aux_sym_7646.F
open MvPolynomial aux_sym_7646.W.AuxNs5389
theorem aux_lem_16399 : AuxStruct136 → auxDef_14181 := fun o N n K _ _ O _ I aux_sym_3308 _ aux_sym_10448 st _ h_step_29777 q G e k _ φ x hx => by
  have p2 : ∀ f, aux_sym_305 I f → f ∈ I := fun f m => st.le (show f ∈ aux_decl_279 I from m)
  have p1 : I.IsPrime := by
    obtain ⟨P, h2, h3, -⟩ := aux_sym_10448.integral K (RingHom.id K)
    rw [show (map (RingHom.id K) : aux_sym_123 N K →+* aux_sym_123 N K) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id] at h3
    exact (Ideal.ext fun f => (h3 f).trans ⟨p2 f, fun hf => AuxNs76.aux_le_lem_7113 I hf⟩ : P = I) ▸ h2
  obtain ⟨L, _, ψ, ξ, hξ⟩ : ∃ (L : Type) (_ : Field L) (ψ : K →+* L) (ξ : Fin N → L), ∀ f, eval₂ ψ ξ f = 0 ↔ f ∈ I :=
    ⟨FractionRing (aux_sym_123 N K ⧸ I), inferInstance, ((algebraMap (aux_sym_123 N K ⧸ I) _).comp (Ideal.Quotient.mk I)).comp C, (algebraMap (aux_sym_123 N K ⧸ I) _).comp (Ideal.Quotient.mk I) ∘ X, fun f => by
      rw [← eval₂_comp_left, eval₂_eta, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]⟩
  obtain ⟨H, h, h1, h2, h3⟩ : ∃ (H : Fin (N - (n + 1)) → aux_sym_123 N K) (h : aux_sym_123 N K), (∀ t, H t ∈ I) ∧ h ∉ I ∧ ∀ f ∈ I, h * f ∈ gen H := by
    have on : aux_sym_7508 I ψ ξ := ⟨fun h0 => p1.ne_top ((Ideal.eq_top_iff_one _).2 (p2 1 fun l => ⟨1, (hξ _).1 (by simp [h0])⟩)), fun f => (hξ f).2⟩
    obtain ⟨m, H, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
    obtain rfl : gen H = I := e
    have fr : ∀ (k : Type) [Field k] (φ : K →+* k) x, aux_sym_7508 (gen H) φ x → (∃ (ι : Fin (N - (n + 1)) → Fin m) (κ : _), eval₂ φ x (aux_sym_14 H ι κ) ≠ 0) ∧
        ∀ (ι : Fin (N - (n + 1) + 1) → Fin m) (κ : _), eval₂ φ x (aux_sym_14 H ι κ) = 0 := fun k _ φ x hx => by
      obtain ⟨w, h1, h2⟩ := aux_sym_10448.smooth k φ x hx.1 hx.2
      exact ((((o.gen N K _ H).1 k φ x).2 hx).2 n w ⟨h1, h2⟩).2
    obtain ⟨ι, κ, h, h1, h2⟩ := o.aux_sym_9916 N _ K _ H (fun k _ φ x hx => (fr k φ x hx).1) (fun ι κ => AuxNs76.aux_le_lem_7113 _ ((hξ _).1 ((fr L ψ ξ on).2 ι κ))) L ψ ξ on
    exact ⟨H ∘ ι, h, fun t => Ideal.subset_span ⟨ι t, rfl⟩, fun h0 => h2 ((hξ _).2 (Ideal.mul_mem_right _ _ h0)), fun f hf => aux_sym_5345.mem_of_ideal_lem_10 h1 hf⟩
  have aux_sym_838 : (gen G).IsPrime := e ▸ Ideal.comap_isPrime _ _
  have mG : ∀ f, f ∈ gen G ↔ map (algebraMap O K) f ∈ I := fun f => e ▸ Iff.rfl
  have h_step_49723 : ∀ j, G j ∈ gen G := fun j => Ideal.subset_span ⟨j, rfl⟩
  rw [← e] at h_step_29777
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := h_step_29777 k φ x hx.1 hx.2
  obtain ⟨ι, κ, h0⟩ := ((((o.gen N O _ G).1 k φ x).2 hx).2 n w ⟨aux_sym_3055, aux_sym_2416⟩).2.1
  obtain ⟨P, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := o.fld_946 N _ O k φ (G ∘ ι) κ x (fun j => hx.2 _ (h_step_49723 _)) h0
  obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := (o.gen N O _ (G ∘ ι)).2.2.2 K (algebraMap O K)
  obtain ⟨u, u1, aux_sym_8753⟩ := swap ψ ξ H (aux_sym_10091 (algebraMap O K) (G ∘ ι)) h κ (fun t => (hξ _).2 (h1 t)) (fun t => (hξ _).2 ((mG _).1 (h_step_49723 _))) (fun e => h2 ((hξ _).1 e))
    (fun t => h3 _ ((mG _).1 (h_step_49723 _))) fun e => h0 (hx.2 (aux_sym_14 (G ∘ ι) id κ) ((mG _).2 (aux_sym_6691 _ id κ ▸ (hξ _).1 e)))
  obtain ⟨h₀, v, v0, e'⟩ := clear (A := O) (u * h)
  have n0 : h₀ ∉ P := fun m => by
    obtain ⟨g, aux_sym_6713, g1⟩ := (aux_sym_4257 _).1 m
    have := (hξ _).2 ((mG _).1 ((aux_sym_838.mem_or_mem (Ideal.span_mono (Set.range_comp_subset_range ι G) g1)).resolve_left fun z => aux_sym_6713 (hx.2 g z)))
    rw [e', eval₂_mul, eval₂_mul, eval₂_C] at this
    exact mul_ne_zero (mul_ne_zero u1 fun e => h2 ((hξ _).1 e)) ((map_ne_zero ψ).2 v0) this
  choose g aux_sym_6713 g1 using fun j => (aux_sym_4257 (G j)).1 (by
    obtain ⟨a, a0, a1⟩ := aux_decl_16 (K := K) (gen (G ∘ ι)) (h₀ * G j) (by
      rw [← aux_sym_8407, map_mul, e', mul_right_comm, mul_assoc u]
      exact Ideal.mul_mem_right _ _ (aux_sym_5345.mem_of_ideal_lem_10 aux_sym_8753 (h3 _ ((mG _).1 (h_step_49723 j)))))
    exact (aux_sym_1323.mem_or_mem ((aux_sym_1323.mem_or_mem ((aux_sym_4257 _).2 ⟨1, by simp, by rwa [one_mul]⟩)).resolve_left fun z => a0 (aux_sym_1492 a z))).resolve_left n0)
  refine ⟨ι, κ, ∏ j, g j, fun j => Ideal.mem_of_dvd _ (mul_dvd_mul_right (Finset.dvd_prod_of_mem g (Finset.mem_univ j)) _) (g1 j), ?_⟩
  rw [eval₂_mul, eval₂_prod]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => aux_sym_6713 j) h0
end aux_sym_7646.F
