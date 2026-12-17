import Proofs.NumberField.NumberFieldMvpolyAlgHomEq4
import Proofs.General.AuxLemmas795
import Proofs.NumberField.NumberFieldMvpolyFinrankLe26

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial AuxNs3019.AuxNs3294 aux_sym_5167.V.aux_sym_7037

namespace AuxNs6294

variable {K : aux_decl_563} {A : AuxNs6036 K} {r m : ℕ} {c : A.AuxNs6103 (r + 1)}
  {ρ : Fin m → MvPolynomial (Fin (r + 1)) K} {ω : AuxNs3590 ρ} {G₁ : ω.AuxNs4382}
  {f : Additive (A.AuxStruct13 (algebraMap K aux_sym_335)) ≃+ G₁.AuxStruct13 aux_sym_335}

theorem aux_sym_10705 {τ L : Type} [CommRing L] {a a' : ℕ} {y : τ → L} {x : L} (h : a ≤ a')
    (hx : aux_sym_9536 a y x) : aux_sym_9536 a' y x := by
  obtain ⟨H, hH, hb, aux_sym_398⟩ := hx
  exact ⟨H, hH, NumberFieldMvpolyNs36.aux_sym_6714 h hb, aux_sym_398⟩

theorem aux_lem_23363 (hf : ∀ P x, (f (.ofMul P)).AuxNs346 x ↔ c.AuxNs5668 P x) {a a' : ℕ} (ha : a ≤ a')
    {H : AddSubgroup (G₁.AuxStruct13 aux_sym_335)} (hH : G₁.mvpolyFinsetDef_13 a H) :
    c.mvpolyFinsetDef_13 a' (AuxNs5806.aux_decl_258 f H) := by
  obtain ⟨L, _, _, _, _, δ, o, b, T, hδ, hbo, hind, hsize, hmem⟩ := hH
  refine ⟨L, inferInstance, inferInstance, o, b, T, hbo, hind, fun l => aux_sym_10705 ha (hsize l),
    fun P y hy => ?_⟩
  rw [AuxNs5806.aux_iff_lem_1904, hmem]
  have hP := (hf P y).2 hy
  refine forall_congr' fun q => forall_congr' fun e => forall_congr' fun hq => ?_
  rw [NumberFieldMvpolyNs36.aeval_iff_of_mvpoly_lem_12 hδ hq, NumberFieldMvpolyNs36.aeval_iff_of_mvpoly_lem_12 hP hq]

theorem aux_sym_7477 {κ : Type} {σ : κ → MvPolynomial (Fin (r + 1)) K} (hσ : AuxNs70 σ)
    (hf : ∀ P x, (f (.ofMul P)).AuxNs346 x ↔ c.AuxNs5668 P x) {P : A.AuxStruct13 (algebraMap K aux_sym_335)}
    {x : Fin (r + 1) → aux_sym_335} (hx : c.AuxNs5668 P x) : (f (.ofMul P)).aux_sym_7508 σ ↔ ∀ i, aeval x (σ i) = 0 :=
  forall_congr' fun i => by
    obtain ⟨e, he⟩ := hσ i
    exact NumberFieldMvpolyNs36.aeval_iff_of_mvpoly_lem_12 ((hf P x).2 hx) he

end AuxNs6294

open AuxNs6294 NumberFieldMvpolyNs36 in
theorem aux_lem_4405 : AuxNs6294 := by
  intro aux_sym_3527 presentation aux_sym_7210 G G' aux_sym_5952 resize aux_sym_1557 g K _ θ A r c hc κ σ hσ h_step_34880 F _ h_step_19436 P x n z hPx h_step_28580
    hn hz
  obtain ⟨m, ρ, ω, G₁, f, L, _, _, o, ζ, hρ, span, closed, hΛ, h_step_15124, h_step_53332, hgen, hf⟩ :=
    aux_lem_27 aux_sym_3527 presentation aux_sym_7210 resize hc
  letI : Algebra K F := (IntermediateField.inclusion h_step_19436).toRingHom.toAlgebra
  haveI : IsScalarTower K F aux_sym_335 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F aux_sym_335 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  have h_step_23016 : (f (.ofMul P)).aux_sym_7508 σ := (aux_sym_7477 hσ hf hPx).2 h_step_28580
  have h_step_38524 : (n • f (.ofMul P)).AuxNs346 fun l => algebraMap F aux_sym_335 (z l) := by
    rw [← map_nsmul, ← ofMul_pow]
    exact (hf _ _).2 hz
  obtain ⟨H, Q, F'', _, y, hsize, hQ, hPQ, hcos, aux_sym_8921, h_step_43670⟩ :=
    aux_sym_1557 (G g) K θ r (Fin m) κ ρ hρ ω G₁ span closed hΛ h_step_15124 (of_mvpoly_lem_123 (aux_le_lem_22 aux_sym_5952 g) h_step_53332) L o ζ
      hgen σ hσ (fun i => aux_lem_20031 (aux_le_lem_22 aux_sym_5952 g) (h_step_34880 i)) F aux_sym_335 (f (.ofMul P)) n z h_step_23016 hn h_step_38524
  have hrank : finrank ℚ F * finrank F F'' = finrank ℚ (F''.restrictScalars ℚ) := Module.finrank_mul_finrank ℚ F F''
  refine ⟨AuxNs5806.aux_decl_258 f H, (f.symm Q).toMul, F''.restrictScalars ℚ, ‹NumberField F''›, y,
    aux_lem_23363 hf (aux_le_lem_939 aux_sym_5952 g _) hsize, fun t ht => F''.algebraMap_mem ⟨t, ht⟩,
    (hf _ _).1 (by rw [ofMul_toMul, AddEquiv.apply_symm_apply]; exact hQ), ?_, fun b hb w hw => ?_, ?_, ?_⟩
  · rw [AuxNs5806.aux_iff_lem_1904, ofMul_mul, ofMul_inv, map_add, map_neg, ofMul_toMul, AddEquiv.apply_symm_apply,
      neg_add_eq_sub]
    exact hPQ
  · have h1 := hcos _ ((AuxNs5806.aux_iff_lem_1904 f H b).1 hb)
    rw [← AddEquiv.apply_symm_apply f Q, ← map_add, ← ofMul_toMul (f.symm Q), ← ofMul_mul] at h1
    exact (aux_sym_7477 hσ hf hw).1 h1
  · rw [← hrank]
    exact (Nat.mul_le_mul_left _ aux_sym_8921).trans (aux_le_lem_5920 aux_sym_5952 g _)
  · refine h_step_43670.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast aux_le_lem_939 aux_sym_5952 g _) ?_)
    linarith [aux_sym_5167.V.AuxNs417.log_le_lem_384 F]

end AuxNs4536
