module
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs6488

private theorem aeval_eq_of_mvpoly_alg_hom_lem_17 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem aeval_eq_of_mvpoly_ring_hom_lem_17 {σ A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (w : σ → A)
    (q : MvPolynomial σ ℤ) : aeval (fun l => g (w l)) q = g (aeval w q) :=
  aeval_eq_of_mvpoly_alg_hom_lem_17 g.toIntAlgHom w q

theorem aeval_ne_zero_of_mvpoly_alg_hom_lem_2 (S : AuxNs1802) {Ω : Type} [Field Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.AuxStruct13 Ω) (ξ : Fin (S.r + 1) → Ω) (hP : P.AuxNs346 ξ)
    (O : ValuationSubring Ω) (hE : ∀ c, algebraMap S.E Ω c ∈ O) (hξ : AuxNs5239 S.ω.Λ O ξ) {N : ℕ}
    (s : Fin N → S.G.AuxStruct13 S.E) (h_step_41578 : Fin (S.r + 1)) (q : MvPolynomial (Fin (S.r + 1)) ℤ)
    (hcov : ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.AuxStruct13 M),
      ∃ j, ∀ τ, ∃ x, (X - S.const M (S.aux_sym_47 τ (s j))).AuxNs346 x ∧ x h_step_41578 = 1 ∧ aeval x q ≠ 0) :
    ∃ j, ∀ τ, ∃ x, (P - S.const Ω (S.aux_sym_47 τ (s j))).AuxNs346 x ∧ x h_step_41578 = 1 ∧ aeval x q ≠ 0 ∧ (∀ l, x l ∈ O) ∧
      (aeval x q)⁻¹ ∈ O := by
  classical
  let f : S.E →+* O := (algebraMap S.E Ω).codRestrict O hE
  let π : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  letI : Algebra S.k O := (f.comp (algebraMap S.k S.E)).toAlgebra
  letI : Algebra S.E (IsLocalRing.ResidueField O) := (π.comp f).toAlgebra
  letI : Algebra S.k (IsLocalRing.ResidueField O) := ((π.comp f).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E (IsLocalRing.ResidueField O) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let i : O →ₐ[S.k] Ω :=
    { O.subtype with commutes' := fun c => (IsScalarTower.algebraMap_apply S.k S.E Ω c).symm }
  let φ : O →ₐ[S.k] IsLocalRing.ResidueField O := { π with commutes' := fun _ => rfl }
  obtain ⟨o, h_step_6787, h_step_52872, h_step_28739⟩ := hξ
  let a : Fin (S.r + 1) → O := fun l => ⟨ξ l / ξ o, h_step_28739 l⟩
  have hPa : P.AuxNs346 fun l => i (a l) := by
    have h := hP.smul (inv_ne_zero h_step_52872)
    have he : (fun l => i (a l)) = (ξ o)⁻¹ • ξ := funext fun l => by
      show ξ l / ξ o = (ξ o)⁻¹ * ξ l
      rw [div_eq_inv_mul]
    rw [he]
    exact h
  have hao : a o = 1 := Subtype.ext (div_self h_step_52872)
  obtain ⟨X, hX⟩ : ∃ X : S.G.AuxStruct13 (IsLocalRing.ResidueField O), X.AuxNs346 fun l => φ (a l) := by
    refine AuxNs3590.AuxStruct13.aux_sym_4080 S.homogeneous (fun t => ?_) ⟨o, h_step_6787, by show φ (a o) ≠ 0; rw [hao, map_one]; exact one_ne_zero⟩
    have h0 := hPa.aeval_lem_2 S.homogeneous t
    rw [aeval_eq_of_mvpoly_alg_hom_lem_17 i a] at h0
    rw [aeval_eq_of_mvpoly_alg_hom_lem_17 φ a, (map_eq_zero_iff i Subtype.val_injective).1 h0, map_zero]
  obtain ⟨j, hj⟩ := hcov (IsLocalRing.ResidueField O) X
  refine ⟨j, fun τ => ?_⟩
  obtain ⟨x', hx', h_step_44152, h_step_47683⟩ := hj τ
  obtain ⟨o', y, -, hy⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 S.homogeneous (S.aux_sym_47 τ (s j))
  have h_step_35791 : (S.const Ω (S.aux_sym_47 τ (s j))).AuxNs346 fun l => i (f (y l)) :=
    S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) hy
  have h_step_9341 : (S.const (IsLocalRing.ResidueField O) (S.aux_sym_47 τ (s j))).AuxNs346 fun l => φ (f (y l)) :=
    S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k S.E (IsLocalRing.ResidueField O)) hy
  obtain ⟨z, h_step_36422, h_step_52167⟩ := S.G.exists_of_alg_hom_lem_9 i Subtype.val_injective φ a (fun l => f (y l)) hPa h_step_35791 hX h_step_9341
  obtain ⟨u, hu, hzu⟩ := hx'.aux_lem_11091 h_step_52167
  have h_step_8231 : ∀ l, π (z l) = u * x' l := fun l => congrFun hzu l
  have h_step_49849 : π (z h_step_41578) = u := by rw [h_step_8231, h_step_44152, mul_one]
  obtain ⟨b, hb⟩ : ∃ b : O, z h_step_41578 * b = 1 :=
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rw [h_step_49849]; exact hu)).exists_right_inv
  have h_step_5446 : (b : Ω) ≠ 0 := right_ne_zero_of_mul_eq_one (congrArg Subtype.val hb)
  have hπ : ∀ l, π (z l * b) = x' l := fun l => by
    have h1 : u * π b = 1 := by rw [← h_step_49849, ← map_mul, hb, map_one]
    rw [map_mul, h_step_8231]
    linear_combination x' l * h1
  obtain ⟨c, hc⟩ : ∃ c : O, aeval (fun l => z l * b) q * c = 1 := by
    refine ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 ?_).exists_right_inv
    rw [← aeval_eq_of_mvpoly_ring_hom_lem_17 π]
    simp only [hπ]
    exact h_step_47683
  have h_step_29086 : ((aeval (fun l => z l * b) q : O) : Ω) * (c : Ω) = 1 := congrArg Subtype.val hc
  have hx : aeval (fun l => i (z l * b)) q = ((aeval (fun l => z l * b) q : O) : Ω) :=
    aeval_eq_of_mvpoly_ring_hom_lem_17 (algebraMap O Ω) _ q
  refine ⟨fun l => i (z l * b), ?_, ?_, ?_, fun l => (z l * b).2, ?_⟩
  · have h := h_step_36422.smul h_step_5446
    have he : (fun l => i (z l * b)) = (b : Ω) • fun l => i (z l) := funext fun l => by
      show (z l : Ω) * b = (b : Ω) * z l
      ring
    rw [he]
    exact h
  · show ((z h_step_41578 * b : O) : Ω) = 1
    rw [hb]
    rfl
  · rw [hx]
    exact left_ne_zero_of_mul_eq_one h_step_29086
  · rw [hx, inv_eq_of_mul_eq_one_right h_step_29086]
    exact c.2

end AuxNs6488

end AuxNs3019.AuxNs3294
