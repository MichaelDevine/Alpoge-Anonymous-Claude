import Proofs.MvPolynomial.MvpolyPolyMatrix68
import Proofs.Matrix.MatrixTendstoEventually3
import Proofs.Matrix.MatrixLinIndepLinearMap2
import Proofs.Matrix.MatrixLinearMapComplexIff2
import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero4
import Proofs.Matrix.MatrixLinearMapComplexEq8

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix MvPolynomial

variable {g c N δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : V (Fin g) →ₗ[ℝ] V (Fin g)} {T : V (Fin c) →ₗ[ℝ] V (Fin g)}

noncomputable def linearMapComapDef (T : V (Fin c) →ₗ[ℝ] V (Fin g)) : AddSubgroup (V (Fin c)) :=
  (auxDef_3356 g).comap T.toAddMonoidHom

theorem aux_iff_lem_1738 {a : V (Fin c)} : a ∈ linearMapComapDef T ↔ ∃ l, T a = aux_sym_5846 l :=
  exists_congr fun _ => eq_comm

namespace AuxNs5788

theorem aux_le_lem_5962 (h : AuxNs5788 Ω Ω' T) : linearMapComapDef T ≤ auxDef_3356 c := fun a ⟨l, hl⟩ =>
  (h.integral a l hl.symm).imp fun _ => Eq.symm

theorem eq_of_linear_map_lem_36 (h : AuxNs5788 Ω Ω' T) (he : AuxNs5517 Ω e) (δ₀ : δ ≠ 0)
    (aux_sym_1762 : ∀ l, ∃ l', δ • e (aux_sym_5846 l) = aux_sym_5846 l') (range : LinearMap.range T = LinearMap.range e) :
    (∀ l, δ • aux_sym_5846 l ∈ linearMapComapDef T) ∧ ∀ b ∈ auxDef_7210 (linearMapComapDef T), ∃ l, T b = e (aux_sym_5846 l) := by
  let D := ((auxDef_3356 g).map (δ • e).toAddMonoidHom).comap T.toAddMonoidHom
  have le (y) (hy : y ∈ D) : ∃ l, y = aux_sym_5846 l := by
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hy
    exact (aux_sym_1762 l).elim fun l' hl' => h.integral y l' (hl.symm.trans hl')
  have key {x} (hx : AuxNs1177 D x) : δ • x ∈ linearMapComapDef T := by
    refine aux_iff_lem_1738.2 (aux_eq_lem_6472 fun l => ?_)
    obtain ⟨a, ha⟩ := range.ge ⟨δ • aux_sym_5846 l, rfl⟩
    obtain ⟨y, hy⟩ := range.le ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := hx a ⟨_, ⟨l, rfl⟩, (map_nsmul e δ _).symm.trans ha.symm⟩
    refine ⟨-n, ?_⟩
    rw [← h.form, ha, ← he.adjoint, ← hy, he.idempotent, hy, ← Nat.cast_smul_eq_nsmul ℝ, aux_eq_lem_9227] at hn
    rw [aux_eq_lem_2536, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, aux_eq_lem_6377, hn, Int.cast_neg]
  refine ⟨fun l => key fun y hy => (le y hy).elim fun l' k => ⟨_, k ▸ aux_eq_lem_5543 l l'⟩, fun b hb => ?_⟩
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ := aux_mem_lem_141 le (x := δ • b) fun x hx => (hb _ (key hx)).elim fun n hn => ⟨-n, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, aux_eq_lem_9227] at hn ⊢
    rw [aux_eq_lem_2536, mul_neg, hn, Int.cast_neg]⟩
  exact ⟨l, nsmul_right_injective δ₀ (hl.trans (map_nsmul T δ b)).symm⟩

theorem aux_sym_3218 (h_step_54887 : aux_sym_4990 Ω) (h : AuxNs5788 Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • aux_sym_5846 l ∈ linearMapComapDef T) (L : (aux_sym_6119 (Fin g) N → ℂ) →ₗ[ℂ] (Option (Option (Fin c)) → ℂ)) :
    ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (auxDef_1742 c N * (auxDef_3356 c).relIndex (auxDef_7210 (linearMapComapDef T))) ∧
      ∀ a, eval (L (aux_sym_296 N Ω (T a))) Q = 0 := by
  have J₀ := (aux_ne_zero_lem_464 δ₀ h.aux_le_lem_5962 exponent).1
  obtain ⟨R, hR, hi⟩ := AuxNs401.mvpoly_lin_indep_exists_lem (κ := Option (Fin c))
    (((c + 1) * N ^ 2) ^ c * (auxDef_3356 c).relIndex (auxDef_7210 (linearMapComapDef T)))
  rw [Fintype.card_option, Fintype.card_fin] at hR
  rw [auxDef_1742, mul_assoc]
  refine AuxNs401.mvpoly_complex_ne_zero_of_lin_indep_lem_2 (fun a => L (aux_sym_296 N Ω (T a))) hR hi fun hi => ?_
  have form (u) := AuxNs6166.eval (N := N) (Ω := Ω) (x := fun a => L (aux_sym_296 N Ω a)) (w := 1) (fun v => by
    have e : (fun a => L (aux_sym_296 N Ω a) v) =
        ∑ b, (fun _ => L (fun j => if b = j then 1 else 0) v) * fun a => aux_sym_296 N Ω a b := by
      funext x
      rw [LinearMap.pi_apply_eq_sum_univ]
      simp [mul_comm]
    rw [e]
    exact Finset.sum_induction _ _ (fun _ _ => AuxNs6166.add) AuxNs6166.aux_sym_256 fun b _ =>
      (AuxNs6166.const _).mul (aux_lem_24613 h_step_54887 hN b)) (hR u)
  obtain ⟨A, hA⟩ := h.linear
  have e := card_le_of_lin_indep_complex_lem h.aux_sym_5808 hN N₀ (mul_ne_zero c.succ_ne_zero (mul_ne_zero
    (by positivity : ((c + 1) * N ^ 2) ^ c ≠ 0) J₀)) δ₀ h.aux_le_lem_5962 exponent
    (fun u => by
      simpa only [Fintype.prod_unique] using aux_sym_8435.aux_decl_100 h.aux_sym_5808 (α := Unit) (fun _ => h_step_54887) (fun _ => (form u).aux_sym_5811)
        (fun _ => T) (fun _ => A) (fun _ => hA) fun a b => by rw [Fintype.sum_unique, h.form])
    (fun u l hl => funext fun a => by
      obtain ⟨m, hm⟩ := aux_iff_lem_1738.1 hl
      rw [← congrFun ((form u).period m) (T a)]
      simp only [aux_sym_79, map_add, map_smul, hm, ← h.form]) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm c.succ,
    mul_pow _ (_ * _), mul_right_comm, ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) c.succ_ne_zero)

theorem le_of_complex_lem_100 (h_step_54887 : aux_sym_4990 Ω) (h : AuxNs5788 Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • aux_sym_5846 l ∈ linearMapComapDef T) {S : Set (V (Fin g) → ℂ)} (hS : ∀ F ∈ S, AuxNs6166 N Ω 1 F)
    {H : AddSubgroup (V (Fin c))} (hH : ∀ a, a ∈ H ↔ ∀ F ∈ S, F (T ((N : ℝ) • a)) = 0) (le : linearMapComapDef T ≤ H)
    (finite : (linearMapComapDef T).relIndex H ≠ 0) : (linearMapComapDef T).relIndex H ≤
      auxDef_1742 c N * (auxDef_3356 c).relIndex (auxDef_7210 (linearMapComapDef T)) := by
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  obtain ⟨f, L, embeds, hL, hf⟩ := h.complex_iff_lem_49 h_step_54887 hN N₀ δ₀ fun l => aux_iff_lem_1738.1 (exponent l)
  obtain ⟨P, hP⟩ := h.aux_sym_5808.aux_lem_29120
  let φ : V (Fin c) →+ (Fin c → ℂ) ⧸ L := (QuotientAddGroup.mk' L).comp
    (P.toLinearEquiv.toAddMonoidHom.comp (DistribSMul.toAddMonoidHom _ (N : ℝ)))
  have hφ (a) : φ a = (aux_sym_5201 Ω' ((N : ℝ) • a) : (Fin c → ℂ) ⧸ L) := hP ▸ rfl
  have ker : φ.ker = linearMapComapDef T := AddSubgroup.ext fun a => by
    simp only [AddMonoidHom.mem_ker, hφ, QuotientAddGroup.eq_zero_iff, hL, map_smul, aux_iff_lem_1738,
      smul_right_inj N₁]
  have aux_sym_1139 (z) : ∃ a, z = aux_sym_5201 Ω' ((N : ℝ) • a) := ⟨(N : ℝ)⁻¹ • P.symm z, by simp [N₁, ← hP]⟩
  have card : (linearMapComapDef T).relIndex H = Nat.card (H.map φ) := ker ▸ AddSubgroup.relIndex_ker ..
  have fin : (H.map φ : Set ((Fin c → ℂ) ⧸ L)).Finite := Nat.finite_of_card_ne_zero (card ▸ finite)
  refine (card.trans (Set.ncard_eq_toFinset_card _ fin)).trans_le (embeds.aux_lem_451 (fun M => ?_)
    (S := {s | (fun a => s ⬝ᵥ aux_sym_296 N Ω a) ∈ S}) fun z => ?_)
  · refine (h.aux_sym_3218 h_step_54887 hN N₀ δ₀ exponent M).imp fun Q hQ => ⟨hQ.1, hQ.2.1, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := aux_sym_1139 z
    obtain ⟨κ, -, hκ⟩ := hf ((N : ℝ) • a)
    rw [hκ, map_smul, eval_eq_lem_43 hQ.2.1, hQ.2.2, mul_zero]
  · obtain ⟨a, rfl⟩ := aux_sym_1139 z
    obtain ⟨κ, aux_sym_6518, hκ⟩ := hf ((N : ℝ) • a)
    rw [Set.Finite.mem_toFinset, ← hφ, SetLike.mem_coe, ← AddSubgroup.mem_comap, AddSubgroup.comap_map_eq, ker,
      sup_eq_left.2 le, hH, hκ]
    simp only [dotProduct_smul, smul_eq_zero_iff_right aux_sym_6518]
    refine ⟨fun k s hs => k _ hs, fun k F hF => ?_⟩
    obtain ⟨s, hs⟩ := h_step_54887.aux_decl_369 hN N₀ (F := F) (by simpa using (hS F hF).aux_sym_5811) (by simpa using (hS F hF).period)
    obtain rfl : F = fun a => s ⬝ᵥ aux_sym_296 N Ω a := hs.trans (funext fun a => by simp [dotProduct, aux_eq_lem_13289 h_step_54887])
    exact k s hF

end AuxNs5788

theorem aux_lem_4143 : matrixComplexDef_189 := by
  intro g N Ω H S h_step_54887 hN N₀ hS hH
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have closed : IsClosed (H : Set (V (Fin g))) := by
    rw [show (H : Set _) = ⋂ F ∈ S, {x | F x = 0} from Set.ext fun x => by simp [hH]]
    exact isClosed_biInter fun F hF => isClosed_eq (hS F hF).aux_sym_5811.continuous_lem_6 continuous_const
  have period (l) : (N : ℝ) • aux_sym_5846 l ∈ H := (hH _).2 fun F hF => by
    simpa [aux_sym_79, aux_ne_zero_lem_866, (hH _).1 H.zero_mem F hF] using congrFun ((hS F hF).period l) 0
  let W : Submodule ℝ (V (Fin g)) :=
    { carrier := {v | ∀ t : ℝ, t • v ∈ H}
      add_mem' := fun {a b} ha hb t => smul_add t a b ▸ add_mem (ha t) (hb t)
      zero_mem' := fun t => by simp
      smul_mem' := fun s v aux_sym_6589 t => (smul_smul t s v).symm ▸ aux_sym_6589 _ }
  obtain ⟨e, he, hW⟩ := iff_of_submodule_complex_lem_2 h_step_54887 W fun v aux_sym_6589 w hw t => (hH _).2 fun F hF =>
    aux_sym_8435.eq_zero_of_complex_lem_6 (hS F hF).aux_sym_5811 hw (fun s => (hH _).1 (aux_sym_6589 s) F hF) t
  have mem (x) : e x ∈ H := one_smul ℝ (e x) ▸ (hW _).1 (he.idempotent x) 1
  have low (l) : (N : ℝ) • (aux_sym_5846 l - e (aux_sym_5846 l)) ∈ H := by
    rw [smul_sub, ← map_smul]
    exact sub_mem (period l) (mem _)
  obtain ⟨δ, δ₀, hδ⟩ := he.aux_lem_21336 fun K hK => by
    refine ((of_compact_norm_lem (H := H ⊓ e.ker.toAddSubgroup)
      (closed.inter e.ker.closed_of_finiteDimensional) (fun v aux_sym_6589 => ((hW v).2 fun t => (aux_sym_6589 t).1).symm.trans ?_)
      (hK.image (continuous_const_smul (N : ℝ)))).preimage (smul_right_injective _ N₁).injOn).subset ?_
    · simpa using (aux_sym_6589 1).2
    · rintro _ ⟨k, l, rfl⟩
      exact ⟨⟨low l, by simp [he.idempotent]⟩, _, k, rfl⟩
  have aux_sym_1762 (l) : ∃ l', δ • (LinearMap.id - e : _ →ₗ[ℝ] _) (aux_sym_5846 l) = aux_sym_5846 l' := (hδ l).elim fun l' hl =>
    ⟨(δ : ℤ) • l + (-1 : ℤ) • l', by
      rw [aux_lem_8507, aux_eq_lem_10001, aux_eq_lem_10001, ← hl]
      simp [sub_eq_add_neg, Nat.cast_smul_eq_nsmul]⟩
  obtain ⟨c, hc, Ω', T, hT, range⟩ := he.aux_lem_479.matrix_linear_map_le_lem h_step_54887 δ₀ aux_sym_1762
  obtain ⟨exponent, dual⟩ := hT.eq_of_linear_map_lem_36 he.aux_lem_479 δ₀ aux_sym_1762 range
  let H' := H.comap ((N : ℝ) • T).toAddMonoidHom
  have le : linearMapComapDef T ≤ H' := fun a ⟨l, hl⟩ => (congrArg ((N : ℝ) • · ∈ H) hl).mp (period l)
  have finite := aux_ne_zero_lem_1100 δ₀ (H := H')
    (closed.preimage ((N : ℝ) • T).continuous_of_finiteDimensional) (fun v aux_sym_6589 => by
      obtain ⟨y, hy⟩ := range.le ⟨v, rfl⟩
      have zero : T v = 0 := ((hW _).2 fun t => by simpa [H', smul_smul, N₁] using aux_sym_6589 (t * (N : ℝ)⁻¹)).symm.trans
        (by simp [← hy, he.idempotent])
      have form (b) : sym v b = 0 := by rw [← hT.form, zero, aux_eq_lem_2536, aux_eq_zero_lem_719, neg_zero]
      ext i
      · simpa [sym] using form (0, Pi.single i 1)
      · simpa [sym] using form (Pi.single i 1, 0)) le exponent
  have upper := hT.le_of_complex_lem_100 h_step_54887 hN N₀ δ₀ exponent hS (H := H') (fun a => by rw [map_smul]; exact hH _) le finite
  obtain ⟨J₀, lower⟩ := aux_ne_zero_lem_464 δ₀ hT.aux_le_lem_5962 exponent
  replace lower := lower.trans (AddSubgroup.relIndex_le_of_le_right (L := H')
    (fun b hb => (dual b hb).elim fun l hl => (congrArg ((N : ℝ) • · ∈ H) hl).mpr (low l)) finite)
  have bound : (linearMapComapDef T).relIndex H' ≤ auxDef_1742 g N ^ 2 := by
    refine upper.trans ((Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right ((sq _).symm.trans_le (lower.trans upper))
      (Nat.pos_of_ne_zero J₀))).trans ((sq _).symm.trans_le ?_))
    unfold auxDef_1742
    gcongr
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨e, he, mem, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := range.ge ⟨(N : ℝ)⁻¹ • x, rfl⟩
  replace ha : (N : ℝ) • T a = x - e x := by simp [ha, smul_sub, N₁]
  obtain ⟨d, hd⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero finite) bound
  obtain ⟨l, hl⟩ := aux_iff_lem_1738.1 (nsmul_mem ((linearMapComapDef T).nsmul_relIndex_mem (K := H')
    ((congrArg (· ∈ H) ha).mpr (sub_mem hx (mem x)))) d)
  exact ⟨l, by rw [← ha, ← hl, hd, mul_nsmul, map_nsmul, map_nsmul, smul_comm (N : ℝ), smul_comm (N : ℝ)]⟩

end AuxNs4304
