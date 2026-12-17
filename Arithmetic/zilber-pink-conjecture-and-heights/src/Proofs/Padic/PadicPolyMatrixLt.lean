import Proofs.Padic.PadicPolyMatrixEq10
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixFinsetCard15
import Proofs.Matrix.MatrixComplex23
import Proofs.Padic.PadicPolyLocalRingLe
import Proofs.Padic.PadicMatrixDet10
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.B
open Matrix AuxStruct54 K Polynomial IsLocalRing
open L (aux_sym_10576)
open Lie (AuxNs120)
open aux_sym_7836 (aux_sym_3395 AuxNs4060)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open E (aux_sym_274)
variable {p n l : ℕ} [Fact p.Prime]
theorem ring_hom_prime_lt_lem_4 {a : ℂ} (h : IsAlgebraic ℚ a) : aux_sym_4729.Y.aux_sym_2678 (aux_sym_4729.Y.aux_sym_10453 a) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (c : ℕ) => ∀ (p : ℕ) [Fact p.Prime] (e : Loc p) (ι : ℚ_[p] →+* ℂ), c < p →
    (∀ x, e.v.ν (ι x) = ‖x‖) → e.v.σ a = a → ∃ x, ι x = a ∧ a ∈ e.w.V :=
  aux_sym_4729.AuxNs5718.aux_sym_68 9 (ring_hom_prime_lt_lem h) fun R => aux_sym_4729.AuxNs5718.AuxStruct4.aux_lem_7560 R a
variable {H : AuxNs4060 n l}
variable {D : AuxStruct54}
theorem aux_lem_2722 (rel : aux_sym_5566.subringDef_24) (aut : aux_sym_5566.localRingSubringFinsetDef) (aux_sym_5282 : aux_sym_5566.subringDef_17) (aux_sym_1539 : E.auxDef_6171) (aux_sym_8571 : auxDef_13442) : auxDef_1204 := fun D C g s => by
  have aux_sym_6833 := (aux_sym_8571 D _ s g.aux_sym_7269).1
  obtain ⟨σ, u₀, al, e₀, aux_sym_741⟩ := g.aux_sym_8571
  obtain ⟨c₁, -, rel⟩ := rel _ _ _ σ
  obtain ⟨c₂, -, aut⟩ := aut _ _ _ σ
  obtain ⟨c₃, -, aux_sym_5282⟩ := aux_sym_5282 _ _ _ σ
  obtain ⟨𝒟, -, aut⟩ := aut ⊤
  obtain ⟨Q₀, i₀, h_step_41827⟩ : ∃ Q₀, g.P₀ * Q₀ = 1 ∧ ∀ i j, IsAlgebraic ℚ (Q₀ i j) := by
    obtain ⟨P, e⟩ : ∃ P : aux_sym_5046 D.n (algebraicClosure ℚ ℂ), (algebraMap _ ℂ).mapMatrix P = g.P₀ :=
      ⟨fun i j => ⟨_, mem_algebraicClosure_iff.2 (al i j)⟩, rfl⟩
    rw [← e, isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_map_iff] at u₀
    exact ⟨(algebraMap _ ℂ).mapMatrix P⁻¹, by rw [← e, ← map_mul, mul_nonsing_inv _ u₀, map_one],
      fun i j => mem_algebraicClosure_iff.1 (P⁻¹ i j).2⟩
  have bQ := aux_sym_4729.AuxNs5718.of_complex_lem_734 i₀
  choose c h_step_33965 hc using fun x : Fin D.n × Fin D.n => (ring_hom_prime_lt_lem_4 (al x.1 x.2)).ex
  choose c' h_step_33965 hc' using fun x : Fin D.n × Fin D.n => (ring_hom_prime_lt_lem_4 (h_step_41827 x.1 x.2)).ex
  refine ⟨c₁ + c₂ + c₃ + Finset.univ.sup c + Finset.univ.sup c' + 3, by positivity, fun p _ e eg l d α h => ?_⟩
  subst eg
  have h3 : 3 < p := by omega
  obtain ⟨ι, hι⟩ := aux_decl_345 e.toLoc
  have aux_sym_8277 : e.v.σ.mapMatrix Q₀ = Q₀ := right_inv_eq_right_inv (by
    rw [← show e.v.σ.mapMatrix _ = e.toAuxStruct292.P₀ from Matrix.ext e.fix.2.2, ← map_mul]
    exact (congrArg _ i₀).trans (map_one _)) i₀
  choose P aux_sym_918 aux_sym_3199 using fun i j => hc (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (e.fix.2.2 i j)
  choose Q aux_sym_4884 aux_sym_6486 using fun i j => hc' (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (congrFun₂ aux_sym_8277 i j)
  obtain ⟨P, aux_sym_918⟩ : ∃ P, ι.mapMatrix P = e.toAuxStruct292.P₀ := ⟨P, Matrix.ext aux_sym_918⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, ι.mapMatrix Q = Q₀ := ⟨Q, Matrix.ext aux_sym_4884⟩
  rw [← aux_sym_918] at e₀ aux_sym_741 i₀ aux_sym_3199
  have aux_sym_9412 : Function.Injective (ι.mapMatrix (m := Fin D.n)) := Matrix.map_injective ι.injective
  have i₁ : P * Q = 1 := aux_sym_9412 (by rw [map_mul, i₀, map_one])
  have e₁ : ∀ x, P * ad e.toAuxStruct292.H₀.L _ x = ad D.L _ (P *ᵥ x) * P := fun x => aux_sym_9412 (by
    rw [map_mul, map_mul, ι.mapMatrix_apply (ad _ _ _), ι.mapMatrix_apply (ad _ _ _), aux_eq_lem_10227, aux_eq_lem_10227, e₀]
    exact congrArg (ad D.L ℂ · * _) (funext (ι.map_mulVec P x)).symm)
  let φ := (Rat.castHom ℚ_[p]).mapMatrix (m := Fin D.n)
  have aux_sym_5816 : ∀ β, ι.mapMatrix (φ β) = aux_decl_38 β := fun β => Matrix.ext fun _ _ => map_ratCast ι _
  have ok : ∀ c, c < p → aux_sym_5566.AuxNs149 c (e.w.V.comap ι).toSubring := fun c l => ⟨_, (e.aux_sym_3482 _).2 ((hι _).trans_le (by
    rw [norm_inv, Padic.norm_natCast_eq_one_iff.2 (aux_decl_168.coprime_iff_not_dvd.2 (mt aux_decl_168.dvd_factorial.1 l.not_ge)), inv_one])),
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have h_step_33489 : ∀ c, c < p → aux_sym_5566.AuxNs149 c (⊤ : Subring ℚ_[p]) := fun c l => (ok c l).imp fun _ h => ⟨trivial, h.2⟩
  obtain ⟨r1, r2, -⟩ := rel ⊤ _ _ (h_step_33489 c₁ (by omega))
  obtain ⟨-, aux_sym_1252, -⟩ := rel ⊤ _ _ (ok c₁ (by omega))
  obtain ⟨δ, -, k, aux_sym_5336, aux_sym_5555⟩ := ((aut _ (h_step_33489 c₂ (by omega)) (Q * φ α * P)).1 ⟨((IsUnit.of_mul_eq_one_right _ i₁).mul
    ((IsUnit.of_mul_eq_one _ (aux_eq_lem_8832 h)).map φ)).mul (.of_mul_eq_one _ i₁), aux_lem_26692 i₁ e₁ (aux_lem_29620 _ h.2.1.1)⟩).exists
  obtain ⟨k', aux_sym_3657, aux_sym_9236⟩ := (r2 k (r1 ▸ aux_sym_5336)).2.2
  obtain ⟨u, u1, t, t1, k₀, aux_sym_4183, rfl⟩ := (aux_sym_5282 ⊤ _ _ (ok c₃ (by omega)) k' aux_sym_3657).2
  obtain ⟨k₁, aux_sym_7150, aux_sym_9378⟩ := (aux_sym_1252 k₀ aux_sym_4183).2.2
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := ok c₂ (by omega)
  have m₁ : ι.mapMatrix (Q * φ α * P * (u * t)) ∈ e.w.V.toSubring.matrix := by
    rw [← one_smul ℚ_[p] (Q * φ α * P), ← aux_sym_6691, mul_smul, aux_sym_5555, ← smul_mul_assoc, mul_assoc, ← mul_one (u * t), ← aux_sym_9378, ← mul_assoc (u * t),
      ← mul_assoc k, aux_sym_9236, one_mul, map_mul]
    exact mul_mem (fun i j => (e.w.V.comap ι).toSubring.mul_mem aux_sym_8407 (intCast_mem _ _)) (aux_sym_1252 k₁ aux_sym_7150).2.1
  obtain ⟨v, v1, v2⟩ := eq_of_matrix_lem_217 i₁ e₁ (subring_le_lem_4 σ _ u1)
  obtain ⟨ν, τ, rfl, t2⟩ := aux_eq_lem_5265 t1
  obtain ⟨β, h_step_39726, w, dg, h_step_6302⟩ := complex_eq_of_submodule_lem_2 e σ i₀ e₀ aux_sym_741 ν
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 aux_decl_168.ne_zero
  have h_step_23458 : ∀ i, ι (τ i) ≠ 0 := fun i => (_root_.map_ne_zero ι).2 (norm_ne_zero_iff.1 ((t2 i).trans_ne
    (zpow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.2 aux_decl_168.ne_zero)))))
  have m₂ : (diagonal fun i => w i / ι (τ i)) ∈ e.w.V.toSubring.matrix := mem_of_complex_lem_49 fun i => by
    rw [← div_mul_div_cancel₀ (zpow_ne_zero (e.toAuxStruct292.H₀.wt i ⬝ᵥ ν) p0)]
    refine mul_mem (h_step_6302 i) ((e.aux_sym_3482 _).2 ?_)
    rw [map_div₀, map_zpow₀, hι, t2, e.v.hp.2]
    exact div_self_le_one _
  have aux_sym_7320 : ι.mapMatrix P ∈ e.w.V.toSubring.matrix := aux_sym_3199
  have aux_sym_10036 : ι.mapMatrix Q ∈ e.w.V.toSubring.matrix := aux_sym_6486
  have m₃ := mul_mem (mul_mem (mul_mem aux_sym_7320 m₁) m₂) aux_sym_10036
  rw [map_mul, map_mul, map_mul, map_mul, aux_sym_299 (V := ι.mapMatrix v) (B := ι.mapMatrix (φ β)) i₀ (by rw [← map_mul, v2, map_mul]) (by
    rw [aux_sym_5816, dg, ι.mapMatrix_apply (diagonal τ), diagonal_map (map_zero ι), diagonal_mul_diagonal]
    exact congrArg (fun d => _ * diagonal d) (funext fun i => (mul_div_cancel₀ (w i) (h_step_23458 i)).symm)), ← map_mul, ← map_mul] at m₃
  obtain ⟨γ, aux_sym_9368, x1⟩ := norm_le_lem_112 aux_sym_1539 aux_sym_6833 h3 v1 (φ α) (φ β) fun i j => (hι _).symm.trans_le ((e.aux_sym_3482 _).1 (m₃ i j))
  obtain ⟨⟨j, aux_sym_2778⟩, y2⟩ := mul_mem aux_sym_9368 h_step_39726
  obtain ⟨d', aux_sym_7014, aux_sym_619⟩ := coprime_exists_of_norm_lem (p := p) (aux_lem_5129 h aux_sym_2778) fun i j => by
    have : ‖(φ α * φ γ * φ β) i j‖ ≤ 1 := x1 i j
    rw [← map_mul, ← map_mul, mul_assoc] at this
    exact this
  exact ⟨d', _, j, _, aux_sym_7014, aux_sym_619, aux_lem_33225 aux_sym_2778, aux_lem_19064 three_pos (by rw [← aux_eq_lem_13502 aux_sym_2778, aux_eq_lem_7028]; exact (aux_lem_17792 h3 y2).2.1),
    by rw [mul_assoc, aux_eq_lem_8832 aux_sym_2778, mul_one]⟩
end aux_sym_6671.aux_sym_4504.B
