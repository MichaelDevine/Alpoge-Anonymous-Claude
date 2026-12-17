import Proofs.General.AuxDefs32

namespace aux_sym_5167.AuxNs99
namespace IntermediateFieldDerivationNs20
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} (V : AuxNs5 L W) (D : Derivation K L L)

theorem aux_sym_303 (aux_sym_6589 : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) {v : L} (v0 : v ≠ 0) :
    ∃ (a : K) (u : L), a ≠ 0 ∧ V.V.valuation u = 1 ∧ v = algebraMap K L a * u := by
  obtain ⟨a, ha⟩ := aux_sym_6589 v
  have a0 : algebraMap K L a ≠ 0 := fun e => v0 (by simpa [e] using ha)
  exact ⟨a, v / algebraMap K L a, by simpa using a0, by rw [map_div₀, ha, div_self (by simpa using a0)],
    (mul_div_cancel₀ _ a0).symm⟩

theorem aux_lem_21560 (a : K) (u : L) : D (algebraMap K L a * u) = algebraMap K L a * D u := by
  rw [← Algebra.smul_def, ← Algebra.smul_def, D.map_smul]

theorem aux_sym_188 (aux_sym_6589 : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) (hD : ∀ y ∈ V.V, D y ∈ V.V) :
    ∃ δ : Derivation (ResidueField W) V.auxDef_206 V.auxDef_206, ∀ y ∈ V.V, V.aux_sym_27 (D y) = δ (V.aux_sym_27 y) := by
  have z : ∀ y ∈ V.V, V.aux_sym_27 y = 0 → V.aux_sym_27 (D y) = 0 := fun y hy e => by
    rcases eq_or_ne y 0 with rfl | aux_sym_3129
    · rw [map_zero, V.aux_sym_2057]
    obtain ⟨a, u, -, hu, rfl⟩ := aux_sym_303 V aux_sym_6589 aux_sym_3129
    rw [V.aux_lem_5454 hy, map_mul, hu, mul_one] at e
    rw [V.aux_lem_5454 (hD _ hy), aux_lem_21560, map_mul]
    exact mul_lt_one_of_lt_of_le e ((V.V.valuation_le_one_iff _).2 (hD _ ((V.V.valuation_le_one_iff _).1 hu.le)))
  choose l aux_sym_2765 hl using V.aux_eq_lem_833
  have key : ∀ y ∈ V.V, V.aux_sym_27 (D (l (V.aux_sym_27 y))) = V.aux_sym_27 (D y) := fun y hy => by
    rw [← sub_eq_zero, ← V.aux_eq_lem_5028 (hD _ (aux_sym_2765 _)) (hD _ hy), ← map_sub]
    exact z _ (sub_mem (aux_sym_2765 _) hy) (by rw [V.aux_eq_lem_5028 (aux_sym_2765 _) hy, hl, sub_self])
  refine ⟨.mk' { toFun z := V.aux_sym_27 (D (l z)), map_add' a b := ?_, map_smul' c a := ?_ } fun a b => ?_,
    fun y hy => (key y hy).symm⟩
  · rw [← V.aux_sym_3771 (hD _ (aux_sym_2765 _)) (hD _ (aux_sym_2765 _)), ← map_add, ← key _ (add_mem (aux_sym_2765 a) (aux_sym_2765 b)), V.aux_sym_3771 (aux_sym_2765 a) (aux_sym_2765 b),
      hl, hl]
  · obtain ⟨c, rfl⟩ := residue_surjective c
    have m := (V.above c).2 c.2
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, ← V.aux_sym_4371, ← V.aux_sym_6601 m (hD _ (aux_sym_2765 _)), ← aux_lem_21560,
      ← key _ (mul_mem m (aux_sym_2765 a)), V.aux_sym_6601 m (aux_sym_2765 a), hl]
  · have := key _ (mul_mem (aux_sym_2765 a) (aux_sym_2765 b))
    rw [V.aux_sym_6601 (aux_sym_2765 a) (aux_sym_2765 b), hl, hl, D.leibniz, smul_eq_mul, smul_eq_mul,
      V.aux_sym_3771 (mul_mem (aux_sym_2765 a) (hD _ (aux_sym_2765 b))) (mul_mem (aux_sym_2765 b) (hD _ (aux_sym_2765 a))), V.aux_sym_6601 (aux_sym_2765 a) (hD _ (aux_sym_2765 b)),
      V.aux_sym_6601 (aux_sym_2765 b) (hD _ (aux_sym_2765 a)), hl, hl] at this
    exact this

theorem aux_decl_310 {s y : L} (hs : V.V.valuation s = 1) (hy : y ∈ V.V) (h₁ : D s ∈ V.V) (h₂ : D (s * y) ∈ V.V) :
    D y ∈ V.V := by
  have := sub_mem h₂ (mul_mem hy h₁)
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_right, ← V.V.valuation_le_one_iff, map_mul, hs,
    one_mul] at this
  exact (V.V.valuation_le_one_iff _).1 this

theorem aux_sym_1762 (aux_sym_6589 : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) {x : L}
    (hp : ∀ p : K[X], aeval x p ∈ V.V ↔ ∀ n, p.coeff n ∈ W) (hx : D x ∈ V.V) {r : L} (hr : r ∈ K⟮x⟯) (m : r ∈ V.V) :
    D r ∈ V.V := by
  have poly : ∀ p : K[X], aeval x p ∈ V.V → D (aeval x p) ∈ V.V := fun p h => by
    rw [D.map_aeval, smul_eq_mul]
    refine mul_mem ((hp _).2 fun n => ?_) hx
    rw [coeff_derivative]
    exact mul_mem ((hp p).1 h _) (add_mem (natCast_mem W n) (one_mem W))
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff K r).1 hr
  rcases eq_or_ne (aeval x q) 0 with q0 | q0
  · simp [q0]
  obtain ⟨a, u, a0, hu, e⟩ := aux_sym_303 V aux_sym_6589 q0
  have h_step_17221 : algebraMap K L a ≠ 0 := by simpa using a0
  have mu := (V.V.valuation_le_one_iff _).1 hu.le
  have e₁ : u = aeval x (C a⁻¹ * q) := by rw [map_mul, aeval_C, e, map_inv₀, inv_mul_cancel_left₀ h_step_17221]
  have e₂ : u * (aeval x p / aeval x q) = aeval x (C a⁻¹ * p) := by
    rw [e₁, map_mul, map_mul, mul_assoc, mul_div_cancel₀ _ q0]
  exact aux_decl_310 V D hu m (e₁ ▸ poly _ (e₁ ▸ mu)) (e₂ ▸ poly _ (e₂ ▸ mul_mem mu m))

variable [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L] (h : AuxStruct336) (hW : ∀ q : ℚ, (q : K) ∈ W) {x : L}
  (hx : AuxNs3684 K V.V x)
include h hW hx

theorem aux_decl_8 : ∃ s : Finset L, (∀ y ∈ s, y ∈ V.V) ∧ ∀ D : Derivation K L L, D x ∈ V.V → (∀ y ∈ s, D y ∈ V.V) →
    ∀ y ∈ V.V, D y ∈ V.V := by
  classical
  obtain ⟨-, aux_sym_6589, -, hp⟩ := (h.basic K L W hW).2.2.1 V
  obtain ⟨t, hp⟩ := hp x hx
  obtain ⟨-, -, -, -, cl, -, -, den, -⟩ := h.closure K L W hW x t
  obtain ⟨β, -, -, m, -, -, hβ⟩ := (h.frame K L W hW x t).2.2
  have aux_sym_1920 : ∀ a, β a ∈ V.V := fun a => ((cl _).1 (m a)).2 V hx
  refine ⟨Finset.univ.image β, by simpa using aux_sym_1920, fun D aux_sym_3501 aux_sym_3338 y hy => ?_⟩
  have : ∀ z ∈ aux_sym_2147 W.toSubring x, D z ∈ V.V := fun z hz => by
    rw [← β.sum_repr z, map_sum]
    refine sum_mem fun a _ => ?_
    have r := hβ z ((cl z).1 hz).2 a V hx
    rw [IntermediateField.smul_def, smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem r (aux_sym_3338 _ (by simp))) (mul_mem (aux_sym_1920 a) (aux_sym_1762 V D aux_sym_6589 hp aux_sym_3501 (β.repr z a).2 r))
  obtain ⟨s, ms, hs, e⟩ := den V hx y hy
  exact aux_decl_310 V D hs hy (this _ ms) (this _ e)

theorem aux_sym_10934 (hD : D x = 1) : ∀ y ∈ V.V, D y ∈ V.V := by
  obtain ⟨s, m, hs⟩ := aux_decl_8 V h hW hx
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨_, aux_sym_6589, mv, -⟩ := hV V
  refine hs D (hD ▸ one_mem _) fun y hy => by_contra fun n => ?_
  obtain ⟨z, hz, top⟩ := s.exists_max_image (fun z => V.V.valuation (D z)) ⟨y, hy⟩
  rw [← V.V.valuation_le_one_iff, not_le] at n
  have aux_sym_7269 := n.trans_le (top y hy)
  have pos := zero_lt_one.trans aux_sym_7269
  have z0 : D z ≠ 0 := by simpa using pos.ne'
  have e : ∀ w, ((D z)⁻¹ • D) w = (D z)⁻¹ * D w := fun _ => rfl
  have small : V.V.valuation (((D z)⁻¹ • D) x) < 1 := by rwa [e, hD, mul_one, map_inv₀, inv_lt_one₀ pos]
  have aux_sym_4537 := (V.V.valuation_le_one_iff _).1 small.le
  obtain ⟨δ, hδ⟩ := aux_sym_188 V ((D z)⁻¹ • D) aux_sym_6589 (hs _ aux_sym_4537 fun w hw => by
    rw [← V.V.valuation_le_one_iff, e, map_mul, map_inv₀, inv_mul_le_one₀ pos]; exact top w hw)
  have := aux_lem_9664 ((mv x).1 hx)
  have d0 := eq_zero_of_derivation_lem_18 inferInstance δ ((hδ x hx.1).symm.trans ((V.aux_lem_5454 aux_sym_4537).2 small))
  have := hδ z (m z hz)
  rw [d0, e, inv_mul_cancel₀ z0, V.aux_lem_22769] at this
  exact one_ne_zero this

end IntermediateFieldDerivationNs20
open IntermediateFieldDerivationNs20 aux_sym_6463.V

theorem aux_lem_28307 (h : AuxStruct336) : auxDef_10453 := by
  intro K L _ _ _ _ _ _ W hW d d0 V x hx
  obtain ⟨-, aux_sym_6589, -, hp⟩ := (h.basic K L W hW).2.2.1 V
  have x0 := aux_ne_zero_lem_975 d0 (hp x hx).1
  have e : ∀ w, ((d x)⁻¹ • d) w = d w / d x := fun _ => (div_eq_inv_mul _ _).symm
  have k := aux_sym_10934 V ((d x)⁻¹ • d) h hW hx (by rw [e, div_self x0])
  obtain ⟨δ, hδ⟩ := aux_sym_188 V _ aux_sym_6589 k
  simp only [e] at k hδ
  refine ⟨x0, fun v => ?_, δ, by rw [← hδ x hx.1, div_self x0, V.aux_lem_22769], fun y hy => ⟨k y hy, hδ y hy⟩⟩
  rcases eq_or_ne v 0 with rfl | v0
  · simp
  obtain ⟨a, u, a0, hu, rfl⟩ := aux_sym_303 V aux_sym_6589 v0
  rw [aux_lem_21560, mul_div_mul_left _ _ (by simpa using a0), div_right_comm, ← V.V.valuation_le_one_iff, map_div₀, hu,
    div_one, V.V.valuation_le_one_iff]
  exact k _ ((V.V.valuation_le_one_iff _).1 hu.le)

end aux_sym_5167.AuxNs99
