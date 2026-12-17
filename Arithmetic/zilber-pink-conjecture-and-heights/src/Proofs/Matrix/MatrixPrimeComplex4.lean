import Proofs.NumberField.NumberFieldMvpolyMatrixEq41
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixPrimeComplex5
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly166
import Proofs.Matrix.MatrixRingHomPrime3
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly104
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.aux_sym_9049
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_10933 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_6671.aux_sym_4504.K Filter
open aux_sym_6671.aux_sym_4504.A hiding aux_sym_6537
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
variable {D : AuxStruct54} {C : D.AuxNs171} {n p d : ℕ} {α : aux_sym_5046 D.n ℚ}
section
variable [Fact p.Prime] {e : aux_sym_6649 D C p} {P : aux_sym_3628 e} {b : aux_sym_5046 e.s.N e.K} {γ : aux_sym_5046 D.n (aux_sym_1633 p)}
end
variable (ty : idealDef_53) (nat : idealRingHomDef_2) (aux_sym_7426 : idealDef_23) (fb : derivationIdealRingHomDef) (aux_sym_1524 : aux_sym_5566.localRingSubringFinsetDef) (aux_sym_7314 : auxDef_6781) (red : aux_sym_4504.auxDef_6625)
include ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red in
theorem aux_lem_2963 (aux_sym_2858 : primeCoprimeDef_6) (aux_sym_9570 : auxDef_2518) (rat : auxDef_14024) (pos : auxDef_4198) : complexDef_45 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := aux_lem_5124 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red D C g s
  obtain ⟨c, cp, h2⟩ := aux_sym_9570 D C g s
  obtain ⟨aux_sym_10146, -, h3⟩ := rat D C g s
  obtain ⟨aux_sym_10046, -, h4⟩ := pos D C g s
  refine ⟨c1 + c + aux_sym_10146 + aux_sym_10046, by omega, fun p _ e q l P b γ η j t bs pp hd fx a => ?_⟩
  have E := h1 p e q (by omega)
  obtain ⟨-, r1, r2⟩ := h3 p e q (by omega) P b γ bs
  have f := ((h4 p e q (by omega)).2.2 P 1 (aux_lem_2307 E bs).1).1 _ _ _ _ (aux_lem_2307 E bs).2
  rw [inv_one, Matrix.one_mul, aux_sym_1498] at f
  obtain ⟨θ, N, cN, hk, adj, ker⟩ := aux_sym_2858 D p aux_decl_168 P.y f.1 t hd
  have gi := aux_eq_lem_15127 (p := p) θ c ▸ ((h2 p e q (by omega)).2 _ (aux_mem_lem_2260 hk)).2
  replace hk := aux_lem_9974 hk c
  replace adj := pow_mem adj c
  obtain ⟨X, hX⟩ := aux_sym_111 (A := θ ^ c - 1) fun a h => by rw [sub_mulVec, (ker c cp a).2 h, one_mulVec, sub_self]
  obtain ⟨Y, hY⟩ := aux_sym_111 (B := θ ^ c - 1) fun a h => (ker c cp a).1 (by rwa [sub_mulVec, one_mulVec, sub_eq_zero] at h)
  generalize θ ^ c = θ at *
  have ty : aux_sym_79 θ P.y = P.y := by
    have := congrArg ((Rat.castHom ℝ).mapMatrix · *ᵥ P.y) hX
    rwa [map_mul, map_sub, map_one, sub_mulVec, one_mulVec, ← mulVec_mulVec, show (Rat.castHom ℝ).mapMatrix (ad D.L ℚ (aux_sym_7755 t)) = _ from
      (L.aux_eq_lem_11692 _).symm, L.aux_eq_lem_10312, show ad D.L ℝ P.y *ᵥ _ = 0 from hd, neg_zero, mulVec_zero, sub_eq_zero] at this
  have ac : (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (aux_sym_7755 t)) = ad D.L ℂ fun i => (t i : ℂ) :=
    (B.aux_eq_lem_10227 _ _).trans (congrArg _ (funext fun _ => Rat.cast_intCast _))
  obtain ⟨S, s1, s2, -⟩ := B.aux_sym_4787 (L.det_ne_zero_lem_7 D.mem) e.hH.1.aux_sym_9261 f.2.1 (e.hH.2.1 ▸ f.2.2.1)
  have aux_sym_7098 : S * P.E * aux_decl_38 θ = aux_decl_38 θ * (S * P.E) := aux_sym_9628 (Rat.castHom ℂ) adj (by
    rw [ac, Commute, SemiconjBy, ← Matrix.mul_assoc, s2, Matrix.mul_assoc, Matrix.mul_assoc, f.2.2.1, e.hH.2.1])
  replace hX := congrArg (Rat.castHom ℂ).mapMatrix hX
  replace hY := congrArg (Rat.castHom ℂ).mapMatrix hY
  rw [map_mul, map_sub, map_one, ac] at hX hY
  change _ = _ * (aux_decl_38 θ - 1) at hY
  have key : ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔ (P.E * aux_decl_38 θ * S) *ᵥ a = a := fun a => ⟨fun h => by
    rw [show aux_decl_38 θ = _ from eq_add_of_sub_eq hX, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, s1, Matrix.mul_assoc, Matrix.mul_assoc, s2]
    simp only [add_mulVec, ← mulVec_mulVec, h, mulVec_zero, zero_add, one_mulVec], fun h => by
    have : aux_decl_38 θ *ᵥ S *ᵥ a = S *ᵥ a := by
      conv_rhs => rw [← h, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_7098, Matrix.mul_assoc, Matrix.mul_assoc, s1,
        Matrix.mul_one, ← mulVec_mulVec]
    rw [← Matrix.one_mul (ad _ _ _), ← s1, Matrix.mul_assoc, ← s2, hY]
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec]
    rw [this, sub_self, mulVec_zero, mulVec_zero]⟩
  obtain ⟨h, -, hu, -, -, c₀, x, u, -⟩ := bs.2.1
  have q : aux_sym_4504.Eq (⟨P.y, P.a, P.E * aux_decl_38 θ * S * P.E⟩ : aux_sym_3628 e) (P.aux_decl_212 (aux_sym_4055 p θ)) := ⟨_, cN.pow_left c, θ, hk, ty.symm, by
    change P.a * _ = _ * P.a
    rw [bs.1, mul_one, one_mul], by
    change P.E * _ = P.E * aux_decl_38 θ * S * P.E
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← aux_sym_7098, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s1, Matrix.one_mul]⟩
  obtain ⟨j', st⟩ := r2 _ gi (let ⟨_, _, _, w, k, o⟩ := aux_mem_lem_1410 u
    aux_sym_4429 (aux_lem_19898 (Q := ⟨P.y, P.a, P.E * aux_decl_38 θ * S * P.E⟩) (aux_lem_21268 w) (aux_lem_21268 w :) k (aux_sym_7579.aux_sym_169 (aux_lem_8419 o))) q)
  have z := E.aux_sym_5103 st.2.2 (aux_sym_4737 (of_complex_lem_815 u _) q) (aux_sym_10933.aux_lem_12270 u j') (.aux_sym_169 E.v (E.K ⊤) (aux_decl_7 u.1) _)
  rw [map_one, mul_one] at z
  have cm : aux_sym_3549 e j * aux_sym_3549 e j' = aux_sym_3549 e j' * aux_sym_3549 e j := by
    rw [← map_mul, ← map_mul, ((r1 _ _ ((r1 η j pp.1).1 _ _ st).1).1 _ _ ((r1 _ _ st).1 _ _ pp.1).1).2.1 (aux_sym_9628 (aux_sym_7115 p) adj (by
      have := ((h2 p e ‹_› (by omega)).2 _ (aux_mem_lem_378 pp.1.1)).1.2 (aux_sym_10311 p (aux_sym_7755 t))
      rwa [fx, show ad D.L (aux_sym_1633 p) (aux_sym_10311 p (aux_sym_7755 t)) = _ from (B.aux_eq_lem_10227 (aux_sym_7115 p) _).symm] at this))]
  rw [key, key, (hu.map (aux_sym_3549 e)).mul_right_cancel z, mulVec_mulVec, show _ * e.C j = _ from cm.symm, ← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.2 ((E.aux_decl_416 e.W.subtype pp.1.2.1).1.1.1.map (aux_sym_3549 e))).eq_iff.symm
end aux_sym_6671.aux_sym_5162.aux_sym_9049
