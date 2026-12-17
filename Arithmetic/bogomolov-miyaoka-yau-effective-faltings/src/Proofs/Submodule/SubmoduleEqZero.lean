import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.Submodule.SubmoduleLocalRingAlgHom
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.Pair.AuxNs1136

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [AuxNs699 k F]
  [AuxNs699 k F']

theorem aux_sym_290 (hL : AuxNs2638) (P : aux_sym_9762 k F) : P.val (0 : F) = 0 := by
  have h := P.alg_hom_eq_lem_71 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926 (0 : k)
  rwa [map_zero] at h

theorem aux_eq_zero_lem_1451 (hL : AuxNs2638) (P : aux_sym_9762 k F) {a : F} (h : P.aux_decl_218 1 a) :
    P.val a = 0 :=
  P.aux_lem_611 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926 (by simpa using h)

theorem aux_ne_zero_lem_1126 (hL : AuxNs2638) (P : aux_sym_9762 k F) {a : F} (ha : a ≠ 0)
    (h : P.aux_sym_61 a = 0) : P.val a ≠ 0 := by
  intro aux_sym_6589
  have h1 := P.aux_sym_1310 hL.aux_sym_7926 (Or.inr h.ge : P.aux_decl_218 0 a)
  rw [aux_sym_6589, map_zero, sub_zero] at h1
  rcases h1 with h1 | h1
  · exact ha h1
  · omega

theorem aux_lem_30682 (hL : AuxNs2638) (P : aux_sym_9762 k F) {a : F} (ha : P.aux_decl_218 0 a)
    (h : P.val a = 0) : P.aux_decl_218 1 a := by
  simpa [h] using P.aux_sym_1310 hL.aux_sym_7926 ha

theorem aux_lem_119 (hL : AuxNs2638) (P : aux_sym_9762 k F) {a : F} (ha : P.aux_decl_218 0 a) (c : k) :
    P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.aux_lem_585 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926
    (P.aux_sym_1816 hL.fld_124 c) ha, P.alg_hom_eq_lem_71 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926]

theorem eq_of_submodule_lem_51 (hL : AuxNs2638) (U : Submodule k (F × F')) (x : aux_sym_9762 k F) (y : aux_sym_9762 k F')
    (w : F') (a b : k) (hU : ∀ u ∈ U, x.aux_decl_218 0 u.1 ∧ y.aux_decl_218 0 (u.2 * w))
    (hab : ∀ u ∈ U, a * y.val (u.2 * w) = b * x.val u.1) (n : ℕ) :
    ∀ q ∈ U ^ n, x.aux_decl_218 0 q.1 ∧ y.aux_decl_218 0 (q.2 * w ^ n) ∧
      a ^ n * y.val (q.2 * w ^ n) = b ^ n * x.val q.1 := by
  have hM := hL.aux_sym_7194
  have hA := hL.aux_sym_3120
  have hC := hL.fld_124
  have hV := hL.aux_sym_7926
  induction n with
  | zero =>
    intro q hq
    rw [pow_zero] at hq
    obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hq
    simp only [Prod.algebraMap_apply, pow_zero, mul_one, one_mul]
    refine ⟨x.aux_sym_1816 hC c, y.aux_sym_1816 hC c, ?_⟩
    rw [x.alg_hom_eq_lem_71 hM hA hC hV, y.alg_hom_eq_lem_71 hM hA hC hV]
  | succ n ih =>
    intro q hq
    rw [pow_succ] at hq
    refine Submodule.mul_induction_on hq (fun q hq u hu => ?_) (fun q r hq hr => ?_)
    · obtain ⟨aux_sym_1386, aux_sym_5010, hq3⟩ := ih q hq
      obtain ⟨hu1, hu2⟩ := hU u hu
      have e2 : (q * u).2 * w ^ (n + 1) = q.2 * w ^ n * (u.2 * w) := by
        rw [Prod.snd_mul, pow_succ]; ring
      rw [e2, Prod.fst_mul]
      refine ⟨by simpa using x.aux_sym_1014 hM aux_sym_1386 hu1, by simpa using y.aux_sym_1014 hM aux_sym_5010 hu2, ?_⟩
      rw [y.aux_lem_585 hM hA hC hV aux_sym_5010 hu2, x.aux_lem_585 hM hA hC hV aux_sym_1386 hu1]
      calc a ^ (n + 1) * (y.val (q.2 * w ^ n) * y.val (u.2 * w))
          = (a ^ n * y.val (q.2 * w ^ n)) * (a * y.val (u.2 * w)) := by ring
        _ = (b ^ n * x.val q.1) * (b * x.val u.1) := by rw [hq3, hab u hu]
        _ = b ^ (n + 1) * (x.val q.1 * x.val u.1) := by ring
    · obtain ⟨aux_sym_1386, aux_sym_5010, hq3⟩ := hq
      obtain ⟨hr1, aux_sym_4352, h_step_19514⟩ := hr
      have e2 : (q + r).2 * w ^ (n + 1) = q.2 * w ^ (n + 1) + r.2 * w ^ (n + 1) := by
        rw [Prod.snd_add, add_mul]
      rw [e2, Prod.fst_add]
      refine ⟨hA k F x 0 _ _ aux_sym_1386 hr1, hA k F' y 0 _ _ aux_sym_5010 aux_sym_4352, ?_⟩
      rw [y.aux_lem_530 hM hA hC hV aux_sym_5010 aux_sym_4352, x.aux_lem_530 hM hA hC hV aux_sym_1386 hr1, mul_add, mul_add, hq3, h_step_19514]

end aux_sym_5167.AuxNs6291.Pair.AuxNs1136
