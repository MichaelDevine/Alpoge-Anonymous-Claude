import Proofs.Polynomial.PolyMatrixDetEq38
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.PowerSeries.PowerSeriesMatrixLocalRingLe
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly166
import Proofs.Matrix.MatrixIdealLocalRingLt2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
open IsLocalRing Polynomial
variable {Λ : AuxStruct24 l} {p : ℕ}
variable {k : Type} [Field k] (γ : aux_sym_8465 H k) (δ : AuxNs1249 H k) (μ : aux_sym_1905 H k) {g g' t t' u : aux_sym_5046 n k}
include γ δ μ
omit γ δ μ
theorem aux_lem_14104 (aux_sym_7314 : aux_sym_4504.auxDef_6781) (reg : idealDef_77) : aux_sym_5162.auxDef_3854 := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.aux_lt_lem_188
  obtain ⟨c', -, hr⟩ := aux_le_lem_6480 reg s.hH.1
  refine ⟨c + s.s.N + 1, by omega, ?_⟩
  rintro p e rfl hp Λ _ j ϱ m m0 ⟨k, aux_sym_5336, rfl⟩ ⟨t1, -, aux_sym_9222⟩ ⟨-, aux_sym_6691⟩ ⟨aux_sym_7167, aux_sym_4350⟩ aux_sym_725 aux_sym_5151 h_step_51152
  have w := aux_lem_14893 aux_sym_7314 e
  obtain ⟨h_step_10282, h_step_55451, -⟩ := hc e.W (w.aux_sym_303 (w.hp.coprime_factorial_of_lt (by omega)))
  obtain ⟨γ, δ, μ, -⟩ := hc ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  obtain ⟨h_step_25787, r1, r2, aux_sym_1252⟩ := γ.aux_lem_3476 t1
  obtain rfl := inv_eq_right_inv r2
  have aux_sym_4629 : ∀ g, ϱ * (ϱ⁻¹ * g * ϱ) = g * ϱ := fun g => by rw [← mul_assoc, ← mul_assoc, r2, one_mul]
  have h_step_41123 : e.C j ∈ G e.H ⊤ ⊤ := by
    rw [← mul_one (e.C j), ← r2, ← mul_assoc, ← aux_sym_4629]; exact mul_mem (mul_mem t1 (aux_lem_7219 aux_sym_4350)) r1
  have nu : ∀ {a : ℂ}, e.v.ν a < 1 → a ∈ e.w.V.nonunits := fun {a} h => e.w.V.mem_nonunits_iff_or.2 ((eq_or_ne a 0).imp_right fun z f =>
    ((e.aux_sym_3482 _).1 f).not_gt (by rw [map_inv₀]; exact (one_lt_inv₀ (e.v.ν.pos z)).2 h))
  obtain ⟨J', aux_sym_6704, aux_sym_2033, aux_sym_8014⟩ := γ.aux_lem_3476 (pow_mem h_step_41123 m)
  have p1 : J' ∈ aux_sym_7328 e.H ℂ Λ := fun y a i f => by_contra fun z => f (h_step_51152 _ (by
    rw [mulVec_mulVec, aux_sym_2033, one_mulVec]; exact fun i z => by_contra fun f => z (a i f)) i z)
  have p2 : e.C j ^ m ∈ aux_sym_7328 e.H ℂ Λ := fun y a => by
    obtain ⟨⟨v, v1⟩, v2⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (J'.mulVecLin.restrict p1) from fun a b f =>
      Subtype.ext (mulVec_injective_of_isUnit (γ.aux_lem_22736 aux_sym_6704).1 (congrArg Subtype.val f))) ⟨y, a⟩
    rwa [← show J' *ᵥ v = y from congrArg Subtype.val v2, mulVec_mulVec, aux_sym_2033, one_mulVec]
  obtain ⟨r, aux_sym_6612, hG⟩ := γ.aux_lt_lem_750 δ μ (γ.aux_le_lem_5300 (pow_mem h_step_41123 m)).1 aux_sym_2033 p1 (γ.aux_sym_1099 (γ.aux_le_lem_5300 aux_sym_6704).1 aux_sym_8014 (by simp) p2)
  rw [← pow_mul] at hG
  let Ω := algebraicClosure ↥(e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)) ℂ
  have : IsAlgClosed Ω := (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed
  obtain ⟨h_step_50126, h_step_17934, aux_sym_5923⟩ := hr c' le_rfl Ω (Nat.cast_ne_zero.2 c'.factorial_ne_zero).isUnit
  obtain ⟨f, f1⟩ : ∃ f : aux_sym_5046 _ Ω, (algebraMap Ω ℂ).mapMatrix f = e.C j := ⟨of fun a b => ⟨_, Ω.algebraMap_mem ⟨(j a b).1, (j a b).2,
    (e.hK.1 _).symm.trans (congrArg Subtype.val (congrFun₂ aux_sym_7167 a b))⟩⟩, rfl⟩
  obtain ⟨h, h1, t, h2, u, h3, h4, h5⟩ := h_step_50126.aux_sym_1344 h_step_17934 (aux_sym_5923 Λ) (AuxNs3190.aux_lem_18527 ⟨h_step_50126, h_step_17934⟩ (algebraMap Ω ℂ) (g := f ^ (m * r))
    (show (algebraMap Ω ℂ).mapMatrix _ ∈ _ by rwa [map_pow, f1]))
  obtain ⟨h', aux_sym_10106, h7, -⟩ := h_step_50126.aux_lem_3476 h1
  have a1 := aux_sym_6413 (algebraMap Ω ℂ) h_step_50126.two h1
  have a2 := aux_sym_6413 (algebraMap Ω ℂ) h_step_50126.two aux_sym_10106
  have a3 := congrArg (algebraMap Ω ℂ).mapMatrix h7
  have aux_sym_6438 : ∀ a b, IsAlgebraic _ ((algebraMap Ω ℂ).mapMatrix h' a b) := fun a b => mem_algebraicClosure_iff.1 (h' a b).2
  have x1 := mul_mem (aux_lem_12449 le_top a1) t1
  obtain ⟨ω, aux_sym_9368⟩ := γ.aux_exists_lem_377 δ μ (pow_mem aux_sym_4350 (m * r)) (fun i hi z => aux_sym_725 i hi (by
      obtain ⟨d, hd⟩ := aux_eq_lem_6182 aux_sym_4350
      obtain ⟨a, ha⟩ := aux_sym_10.aux_ne_zero_lem_562 r2 i
      have v0 : ϱ *ᵥ Pi.single i 1 ≠ 0 := fun o => ha (by simpa using congrFun o a)
      have aux_sym_6589 : e.K.subtype.mapMatrix j *ᵥ ϱ *ᵥ Pi.single i 1 = d i • ϱ *ᵥ Pi.single i 1 := by
        rw [mulVec_mulVec, ← mulVec_smul, ← aux_sym_10.aux_eq_lem_11262, mulVec_mulVec, ← hd, aux_sym_4629]; rfl
      rw [hd, diagonal_pow, diagonal_apply_eq] at z
      obtain ⟨q, hq⟩ := eq_of_prime_lem_69 e.w.V w.hp (nu (e.v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast w.hp.one_lt)))) (fun a b => by
        rw [← map_one e.K.subtype.mapMatrix, ← map_sub, ← map_pow]; exact nu (aux_sym_5151 a b)) v0 aux_sym_6589 (Nat.mul_pos m0 aux_sym_6612).ne' z
      rw [hd, diagonal_apply_eq, aux_sym_8516 w e.K.subtype (by omega) v0 aux_sym_6589 q hq])) (aux_mem_lem_1440 (algebraMap Ω ℂ) h2) (aux_sym_10.aux_lem_13099 (P := (· ∈ aux_sym_10408 e.H ⊤ ⊤ 1)) (one_mem _) (fun _ _ a _ _ => aux_sym_10.aux_mem_lem_2095 trivial a.2 trivial)
      (fun _ _ => mul_mem) (aux_mem_lem_2209 (algebraMap Ω ℂ) h_step_50126.two h3))
    (by rw [← map_mul, h5, map_mul]) x1 (by
      rw [mul_assoc, (SemiconjBy.pow_right (aux_sym_4629 _) _).eq, ← f1, ← map_pow, ← mul_assoc, ← map_mul, h4, map_mul, map_mul, mul_assoc])
  rw [map_mul, map_one] at a3
  generalize (algebraMap Ω ℂ).mapMatrix h = h, (algebraMap Ω ℂ).mapMatrix h' = h' at a1 a2 a3 aux_sym_6438 x1 aux_sym_9368
  have aux_sym_9616 := aux_sym_10.aux_eq_lem_16063 a3 r2
  have it : ∀ g, ϱ⁻¹ * g * ϱ ∈ T e.H ⊤ → h * g * h' ∈ T e.H ⊤ := fun g a => by
    have := aux_mem_lem_2386 (Λ := ⊥) (Λ' := ⊥) δ (γ.aux_le_lem_5300 x1).1 aux_sym_9616 aux_sym_9368 (aux_eq_lem_7985 aux_sym_9368 aux_sym_9616) (by simp) (aux_lem_7219 a)
    rw [mul_assoc h, aux_sym_4629, mul_assoc h, mul_assoc g, ← mul_assoc ϱ, r2, one_mul, ← mul_assoc] at this
    exact sup_le le_rfl (aux_sym_2393 fun i p q => (p q).elim) this
  refine ⟨⟨k, aux_sym_10.AuxNs1249.int (O := e.W) h_step_55451 ?_ (aux_mem_lem_2079 (A := e.W.toSubring) h_step_55451.two aux_sym_5336), rfl⟩, h', ⟨a2, aux_sym_6438, fun τ o => ?_⟩,
    fun g a => ⟨a.1, (inv_eq_left_inv a3).symm ▸ it _ a.2⟩⟩
  · rw [← mul_one k, ← aux_sym_10.aux_eq_lem_1721 (H := e.H) e.μ e.ϖ, ← mul_assoc]
    refine mul_mem (AuxNs3190.aux_lem_18527 ⟨h_step_10282.map e.W.subtype, h_step_55451.map e.W.subtype⟩ e.K.subtype ?_) (aux_lem_7219 (aux_sym_10.subring_mem_lem_12 _ _))
    have := mul_mem (mul_mem a2 (aux_lem_7219 (it _ aux_sym_6691))) a1
    rwa [mul_assoc, mul_assoc, mul_eq_one_comm.1 a3, mul_one, ← mul_assoc, mul_eq_one_comm.1 a3, one_mul] at this
  obtain ⟨-, v, v1, -⟩ := δ.aux_mem_lem_177 (aux_sym_9222 τ o)
  have aux_sym_2778 := mul_mem a1 (aux_sym_6413 τ.toRingHom γ.two a2)
  have y2 := (aux_sym_9368.mul v1).mul (of_ring_hom_lem_12 τ.toRingHom (aux_sym_9368.aux_decl_130 aux_sym_9616))
  rw [mul_assoc h, ← mul_assoc ϱ, r2, one_mul, mul_assoc, show ϱ.map τ = τ.toRingHom.mapMatrix ϱ from rfl, ← map_mul, ← mul_assoc ϱ, r2, one_mul] at y2
  rw [inv_eq_left_inv a3]
  exact ⟨aux_sym_2778, fun a b => let ⟨i, q, _⟩ := y2.ex γ.toAuxStruct77 aux_sym_2778 a; ⟨i, y2.aux_sym_139 b q⟩⟩
end aux_sym_6671.aux_sym_5566
