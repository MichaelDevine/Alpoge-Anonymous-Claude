import Proofs.Matrix.MatrixDetRingHom44
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly108

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs5964
open Matrix Finset AuxStruct54 aux_sym_6671.L Complex Polynomial
open AuxNs6498 (Frame AuxStruct121 Over aux_sym_10430 aux_sym_79 aux_decl_38)
open aux_sym_4504 (aux_sym_6649 AuxNs3051 AuxStruct153)

variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D C p} {d d' : ℕ} {x : aux_sym_3583 D.n ℝ} {δ α β : aux_sym_5046 D.n ℚ} {γ : aux_sym_5527 D.n}
theorem aux_eq_lem_12289 (α β : aux_sym_5046 D.n ℚ) : aux_decl_38 (α * β) = aux_decl_38 α * aux_decl_38 β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem aux_lem_12298 (α β : aux_sym_5046 D.n ℚ) : aux_sym_79 (D' := D) (α * β) x = aux_sym_79 (D' := D) α (aux_sym_79 (D' := D) β x) :=
  (congrArg (· *ᵥ x) (aux_eq_lem_15563 α β)).trans (mulVec_mulVec x _ _).symm
theorem aux_eq_lem_2869 : aux_sym_79 (D' := D) (aux_sym_5088 γ) x = aux_sym_47 γ x := congrFun (aux_sym_122.aux_eq_lem_9447 γ) x
theorem aux_lem_5129 (h : aux_sym_10430 D D d α) (h' : aux_sym_10430 D D d' β) : aux_sym_10430 D D (d * d') (α * β) := by
  obtain ⟨a, b, α', c, l, r, i⟩ := h
  obtain ⟨a', b', β', c', l', r', i'⟩ := h'
  have m : ∀ {α β}, D.Hom D α → D.Hom D β → D.Hom D (α * β) := fun {α β} h h' =>
    ⟨aux_sym_10576.mul h.1 h'.1, fun y k => (congrArg (· ∈ D.X) (aux_lem_12298 α β)).mpr (h.2 _ (h'.2 y k))⟩
  have n : ∀ {d d' : ℕ} {α β : aux_sym_5046 D.n ℚ}, (∀ i j, (d * α i j).den = 1) → (∀ i j, (d' * β i j).den = 1) → ∀ i j,
      ((d * d' : ℕ) * (α * β) i j).den = 1 := fun {d d' α β} h h' i j => by
    rw [show (d * d' : ℕ) * (α * β) i j = (∑ k, (d * α i k).num * (d' * β k j).num : ℤ) by
      simp only [Int.cast_sum, Int.cast_mul, Rat.coe_int_num_of_den_eq_one (h _ _), Rat.coe_int_num_of_den_eq_one (h' _ _),
        mul_apply, mul_sum, Nat.cast_mul, mul_mul_mul_comm (d : ℚ) d'], Rat.den_intCast]
  exact ⟨mul_pos a a', m b b', β' * α', m c' c, by rw [mul_assoc, ← mul_assoc α', l, one_mul, l'],
    by rw [mul_assoc, ← mul_assoc β, r', one_mul, r], fun j k => ⟨n (fun j k => (i j k).1) (fun j k => (i' j k).1) j k,
      mul_comm d' d ▸ n (fun j k => (i' k j).2) (fun j k => (i k j).2) k j⟩⟩
theorem aux_lem_11085 (lv : F.aux_sym_3085) (h : γ ∈ D.aux_sym_5807 3) : aux_sym_10430 D D 1 (aux_sym_5088 γ) :=
  have k : ∀ γ ∈ D.aux_sym_5807 3, D.Hom D (aux_sym_5088 γ) := fun γ h => ((lv D 3).2 γ (((lv D 3).1 γ).1 h).1).2.2
  ⟨one_pos, k γ h, aux_sym_5088 γ⁻¹, k _ (inv_mem h), (aux_eq_lem_10532 γ).2, (aux_eq_lem_10532 γ).1, fun i j => by simp [aux_sym_5088]⟩
theorem of_coprime_lem_8 (c : d.Coprime p) (h : ∀ i j, (d * α i j).den = 1) : aux_sym_8743 e.v (aux_decl_38 α) := fun i j => by
  have := Top.AuxNs6648.aux_lem_1645 e.v.aux_sym_2268 (d * α i j).num
  rwa [← Rat.cast_intCast, Rat.coe_int_num_of_den_eq_one (h i j), Rat.cast_mul, Rat.cast_natCast, map_mul, ← Int.cast_natCast,
    Top.AuxNs6648.aux_sym_303 e.v.aux_sym_2268 e.v.hp.1 (aux_lem_102 _) (Int.natCast_dvd_natCast.not.2 (e.v.hp.1.coprime_iff_not_dvd.1 c.symm)), one_mul] at this
theorem aux_lem_22876 (A : aux_sym_5046 D.n ℤ) : aux_sym_8743 e.v (aux_decl_38 (AuxNs6498.aux_sym_3395 A)) := of_coprime_lem_8 p.coprime_one_left fun i j => by simp
theorem aeval_eq_of_poly_complex_lem_6 {N : ℕ} {w : Fin N → Fin 3} {j : Fin 3} {κ : Type} [Fintype κ] [DecidableEq κ] (q : κ ≃ {a // w a = j})
    {k : aux_sym_5046 N ℂ} (h : aux_sym_6440 w k) (f : ℂ[X]) : aux_sym_6440 w (aeval k f) ∧ aux_sym_7739 q (aeval k f) = aeval (aux_sym_7739 q k) f := by
  induction f using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C, Algebra.algebraMap_eq_smul_one]
    exact ⟨fun i j l => smul_eq_zero_of_right a (one_apply_ne fun z => l.ne (by rw [z])), aux_lem_2259 (R := ℂ) q ▸ rfl⟩
  | add f g a b =>
    rw [map_add, map_add, ← a.2, ← b.2]
    exact ⟨fun i j l => (congrArg₂ (· + ·) (a.1 i j l) (b.1 i j l)).trans (add_zero _), rfl⟩
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, map_mul _ _ Polynomial.X, aeval_X, aeval_X, ← ih.2]
    exact ⟨ih.1.mul h, aux_sym_7797 q ih.1 h⟩

variable (H : aux_sym_10496 e) {c : AuxStruct121 e.w C e.s 3} (aux_sym_9701 : c ∈ e.𝒜 3) {E : AuxStruct153 e}
include H aux_sym_9701
theorem eq_of_ring_hom_lem_148 (aux_sym_1524 : detNormAevalDef) (R : aux_sym_8954 e x δ) {ξ : c.R →+* e.w.V} (o : c.aux_sym_7508 ξ x E) :
    ∃ aux_sym_444 G, e.ι.comp aux_sym_444 = ξ ∧ AuxNs3051 e c e.ringHomDef_149 aux_sym_444 G ∧ aux_sym_6440 e.s.w (G.map (aux_sym_822 e e.ι)) := by
  classical
  obtain ⟨-, ⟨d, cd, hk⟩, fx, wt, hw, hr⟩ := R
  obtain ⟨M, a, aux_sym_9440, z, η, η', K, k, s, s', r, r', g, eq⟩ := aux_sym_105 H aux_sym_9701 aux_sym_9701 cd hk o ((congrArg (c.aux_sym_7508 ξ · E) fx).mpr o)
  have F := (c.fr _ _ _ o).2.1
  have aux_sym_8744 := aux_sym_5325 F (aux_mem_lem_277 o) (e.hH.2.1 ▸ e.hH.1.aux_sym_9261)
  have sp := (aux_sym_1524 D x (aux_mem_lem_277 o) δ hk.2.1.1 (det_ne_zero_of_left_inverse hk.2.2.choose_spec.2.1) fx).2.1
  have aux_sym_1305 : aeval (aux_decl_38 δ) ((minpoly ℚ δ).map (algebraMap ℚ ℂ)) = 0 := (aeval_map_algebraMap ℂ _ _).trans
    ((aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ _).trans (by rw [minpoly.aeval, map_zero]))
  have aux_sym_1372 : ∀ b, ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).eval b = 0 → b ∈ aux_sym_638 δ := fun b h =>
    mem_rootSet.2 ⟨sp.ne_zero, (eval_map_algebraMap _ b).symm.trans h⟩
  obtain ⟨P, ev, h_step_9642⟩ : ∃ P : ℂ[X], (∀ b ∈ aux_sym_638 δ, P.eval b = wt b) ∧ P.map (aux_sym_178 e) = P := by
    let S := (rootSet_finite (minpoly ℚ δ) ℂ).toFinset
    have ev : ∀ b ∈ S, (Lagrange.interpolate S id fun b => (wt b : ℂ)).eval b = wt b := fun b m =>
      Lagrange.eval_interpolate_at_node (fun b => (wt b : ℂ)) (Set.injOn_id _) m
    have dg := Lagrange.degree_interpolate_lt (s := S) (fun b => (wt b : ℂ)) (Set.injOn_id _)
    refine ⟨_, fun b m => ev b ((Set.Finite.mem_toFinset _).2 m),
      eq_of_degrees_lt_of_eval_finset_eq S (degree_map_le.trans_lt dg) dg fun b m => ?_⟩
    have : aux_sym_178 e b = b := sub_eq_zero.1 (e.v.ν.eq_zero.1 ((e.v.ν.nonneg _).eq_of_not_lt' fun l => by
      obtain ⟨q, t⟩ := (hr b ((Set.Finite.mem_toFinset _).1 m)).1 _ l
      have := Top.AuxNs6648.aux_lt_lem_264 e.v.aux_sym_2268 ((e.v.fr _).1.trans_lt t) t
      rw [map_sub e.v.σ, map_ratCast, sub_sub_sub_cancel_right] at this
      exact this.false))
    exact (congrArg (Polynomial.eval · _) this.symm).trans ((eval_map_apply _ b).trans (by rw [ev b m, map_intCast]))
  have a0 : ad D.L ℂ (I • aux_sym_135 x) = aeval (aux_decl_38 δ) P := eq_of_poly_complex_lem_4 sp.map aux_sym_1305 fun b z h t => by rw [hw z b h, aeval_eval_eq_of_poly_lem_12 h, ev b (aux_sym_1372 b t)]
  have hP : aux_sym_260 e.s E x = aeval k P := aux_decl_336 F ((F.2.1 _).symm.trans (a0 ▸ aeval_eq_of_poly_matrix_lem_8 eq P))
  have aux_sym_5270 : aeval k ((minpoly ℚ δ).map (algebraMap ℚ ℂ)) = 0 :=
    aux_decl_336 F ((aeval_eq_of_poly_matrix_lem_8 eq _).symm.trans (by rw [aux_sym_1305, Matrix.mul_zero, Matrix.zero_mul]))
  obtain ⟨ζ, rfl⟩ := ring_hom_eq_of_det_lem e H.aux_sym_9957 H.aux_sym_7314 a z (fun j => η' (c.t j) - η (c.t j)) (det_of_ring_hom_complex_lem (z := ξ)
    (B := (aux_sym_7739 e.s.low k - 1) * aux_sym_7739 e.s.low K) (by
      rw [sub_mul, one_mul, ← aux_sym_7797 _ g.1 r.aux_sym_1573.1, transpose_sub, mul_sub, ← r.aux_sym_7980, ← r'.aux_sym_7980, s, s', ← sub_mul]
      exact congrArg (· * _) (Matrix.ext fun i j => (congrArg (aux_sym_822 e z) (map_sub (a.d i) _ _)).trans (map_sub _ _ _))) (by
      rw [det_mul, map_mul]
      refine one_le_mul_of_one_le_of_one_le (det_le_lem_11 fun b y aux_sym_3129 h => not_lt.1 fun l => ?_)
        (det_le_lem_11 fun b y aux_sym_3129 h => (r.aux_sym_1573.aux_sym_7358 _ b y aux_sym_3129 h).ge)
      replace h : aux_sym_7739 e.s.low k *ᵥ y = (b + 1) • y := by rw [add_smul, one_smul, ← h, sub_mulVec, one_mulVec, sub_add_cancel]
      have m := aux_sym_1372 _ ((smul_eq_zero.1 ((aeval_eval_eq_of_poly_lem_12 h _).symm.trans (by
        rw [← (aeval_eq_of_poly_complex_lem_6 _ g.1 _).2, aux_sym_5270]; exact zero_mulVec y))).resolve_right aux_sym_3129)
      have u : aux_sym_7739 e.s.low (aux_sym_260 e.s E x) *ᵥ y = (1 : ℂ) • y := by rw [aux_sym_8744.aux_sym_7739]; simp
      have x0 : aux_sym_135 x ≠ 0 := fun t => aux_sym_3129 (by
        rw [aux_sym_260, t, smul_zero, mulVec_zero, aux_eq_zero_lem_1359, one_smul] at u; exact u.symm.trans (zero_mulVec y))
      have aux_sym_3081 : aux_decl_38 δ *ᵥ aux_sym_135 x = (1 : ℂ) • aux_sym_135 x := by
        rw [one_smul]; exact (eq_of_matrix_lem_759 (aux_sym_4062 δ) x).symm.trans (congrArg aux_sym_135 fx)
      rw [hP, (aeval_eq_of_poly_complex_lem_6 _ g.1 _).2, aeval_eval_eq_of_poly_lem_12 h, ev _ m, (hr _ m).2 1 (aux_sym_1372 _ ((smul_eq_zero.1 ((aeval_eval_eq_of_poly_lem_12 aux_sym_3081 _).symm.trans (by
        rw [aux_sym_1305, zero_mulVec]))).resolve_right x0)) (by rwa [add_sub_cancel_right]), (smul_eq_zero.1 ((hw _ 1 aux_sym_3081).symm.trans (by
          rw [aux_sym_8511, smul_mulVec, aux_sym_6513, smul_zero]))).resolve_right x0, zero_smul, one_smul] at u
      exact aux_sym_3129 u.symm)) fun j => ⟨0, (map_zero _).trans ((map_sub z _ _).trans (sub_eq_zero.2
        (DFunLike.congr_fun (s'.trans s.symm) (c.t j)))).symm⟩
  obtain ⟨G₀, u₀⟩ := aux_sym_1707 H aux_sym_9440 ζ
  obtain ⟨G, u⟩ := aux_sym_1707 H aux_sym_9701 (ζ.comp η)
  have t : ζ.comp η = ζ.comp η' := RingHom.ext fun y => Subtype.ext (Subtype.ext (congrArg (fun t : e.w.V => t.1)
    (DFunLike.congr_fun (s.trans s'.symm) y)))
  have v := r'.fr ζ G₀ G rfl u₀ (t ▸ u)
  obtain ⟨K', -, i⟩ := r.aux_sym_1573.aux_decl_130
  rw [Matrix.map_mul, mul_assoc, ← r.fr ζ G₀ G rfl u₀ u, ← mul_assoc, ← mul_assoc,
    (IsUnit.of_mul_eq_one_right K' i).mul_left_inj] at v
  refine ⟨_, G, s, u, aux_lem_5231 aux_sym_8744 (h' := (aux_sym_260 e.s E x).map (aux_sym_178 e)) (fun i j l => (congrArg (aux_sym_178 e) (aux_sym_8744 i j l)).trans (by
    split_ifs <;> simp)) ?_⟩
  rw [hP, aeval_eq_of_poly_matrix_lem_8 v, ← congrArg (aeval (k.map (aux_sym_178 e))) h_step_9642]
  exact congrArg (· * _) (map_aeval_eq_aeval_map (ψ := (aux_sym_178 e).mapMatrix) (RingHom.ext fun a => Matrix.ext fun i j => by
    simp [algebraMap_matrix_apply, apply_ite e.v.σ]) P k).symm

theorem aux_sym_5134 {ξ : c.R →+* e.W} {G : aux_sym_5046 e.s.N e.W} (o : c.aux_sym_7508 (e.ι.comp ξ) x E) (u : AuxNs3051 e c e.ringHomDef_149 ξ G)
    (fl : aux_sym_6440 e.s.w (G.map (aux_sym_822 e e.ι))) : ∃ b ∈ e.𝒜 3, ∃ aux_sym_444 φ E', b.aux_sym_7508 (e.ι.comp aux_sym_444) x E' ∧ AuxNs6498.Lift b φ ∧ AuxNs6498.AuxNs6441 (e.Φ b φ) ∧
      e.ringHomDef_149.comp aux_sym_444 = RingHom.comp aux_sym_444 φ := by
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 e.v.hp.1.ne_zero
  have inj : ∀ y, aux_sym_822 e e.ι y = 0 → y = 0 := fun y h => Subtype.ext (Subtype.ext h)
  obtain ⟨φ, f, t⟩ := id u
  obtain ⟨g, ⟨⟨aux_sym_9835, -⟩, -⟩, rfl⟩ := H.wn 3 c aux_sym_9701 φ f ξ G t
  obtain ⟨Y, t, eq⟩ := t
  have fg : aux_sym_6440 e.s.w g := fun i j l => inj _ ((mul_eq_zero.1 (((map_mul _ _ _).symm.trans (congrArg _
    (diagonal_mul _ g i j).symm)).trans (fl i j l))).resolve_left (by rw [map_pow, map_natCast]; exact pow_ne_zero _ p0))
  obtain ⟨g', i⟩ := aux_sym_9835.exists_left_inv
  let q := Equiv.refl {a // e.s.w a = 2}
  let ρ := (IsLocalRing.residue e.w.V).comp e.ι
  have aux_sym_6754 : Y.map ρ = 1 := (Matrix.ext fun i j => sub_eq_zero.1 ((map_sub ρ _ _).symm.trans (by
    obtain ⟨y, h⟩ := Ideal.mem_span_singleton'.1 ((H.ty 3 c aux_sym_9701 φ f _ _ Y t).1 i j)
    exact (congrArg ρ h.symm).trans (by
      rw [map_mul, show ρ p = 0 from (IsLocalRing.residue_eq_zero_iff _).2 ((aux_iff_lem_1959 e).not.2 (not_le.2
        ((congrArg e.v.ν (map_natCast (aux_sym_822 e e.ι) p)).trans_lt (aux_lem_102 _)))), mul_zero])))).trans (Matrix.map_one ρ ρ.map_zero ρ.map_one)
  obtain ⟨b, aux_sym_9404, η, k, y, φ', aux_sym_7136, ⟨E', o'⟩, s, f', h_step_33610⟩ := e.fld_1150.can 3 c aux_sym_9701 φ _ x E f o
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by
      have := (isUnit_det_of_left_inverse ((aux_sym_7797 q (fg.aux_decl_130 i) fg).symm.trans ((congrArg (aux_sym_7739 q) i).trans (aux_lem_2259 q)))).map ρ
      refine fun z => this.ne_zero (Eq.trans ?_ z)
      refine (ρ.map_det _).trans ((congrArg det (Matrix.ext fun i j => ?_)).trans ((ρ.comp ξ).map_det _).symm)
      have := congrFun (congrFun ((congrArg (Matrix.map · ρ) eq).trans (Matrix.map_mul.trans (by rw [aux_sym_6754, one_mul]))) i) j
      have w := e.hH.2.2 i
      rw [map_apply, aux_sym_4504.aux_sym_2935, diagonal_mul, show (1 - e.H.wt i ⬝ᵥ e.μ).toNat = 0 by have := i.2; omega, pow_zero, one_mul] at this
      exact this))
  obtain ⟨K, r, -⟩ := aux_decl_340 H aux_sym_9404 aux_sym_9701 dvd_rfl dvd_rfl p.coprime_one_left (aux_lem_5485 one_pos) aux_sym_7136 o' (by rw [s, aux_lem_7875]; exact o)
  obtain ⟨ζ, rfl⟩ := ring_hom_eq_of_det_lem e H.aux_sym_9957 H.aux_sym_7314 b y _ (det_of_ring_hom_complex_lem r.aux_sym_7980 (det_le_lem_11 fun b y aux_sym_3129 h => (r.aux_sym_1573.aux_sym_7358 _ b y aux_sym_3129 h).ge))
    fun j => ⟨_, (DFunLike.congr_fun s (c.t j)).symm⟩
  obtain rfl : ζ.comp η = ξ := RingHom.ext fun y => Subtype.ext (Subtype.ext (congrArg (fun t : e.w.V => t.1) (DFunLike.congr_fun s y)))
  obtain ⟨_, Y', t', rfl⟩ := H.fb 3 b aux_sym_9404 φ' f' ζ
  have v := r.fr ζ _ _ rfl ⟨φ', f', Y', t', rfl⟩ u
  obtain ⟨K', g', i'⟩ := r.aux_sym_1573.aux_decl_130
  obtain ⟨-, -, h, hΦ⟩ := (e.fld_1150.phi 3 b aux_sym_9404).2.2 φ' f'
  obtain ⟨Ψ, j⟩ : ∃ Ψ, Ψ * (e.Φ b φ').map (aux_sym_822 e (e.ι.comp ζ)) = 1 := IsUnit.exists_left_inv (by
    rw [hΦ, Matrix.map_mul, diagonal_map (map_zero _)]
    exact (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun a => by rw [map_pow, map_natCast]; exact (pow_ne_zero _ p0).isUnit)).mul
      (h.isUnit.map (aux_sym_822 e (e.ι.comp ζ)).mapMatrix))
  have := ((g'.1.map (map_zero (aux_sym_178 e))).mul (fl.mul r.aux_sym_1573.1)).mul ((aux_sym_6440.map h_step_33610 (map_zero _)).aux_decl_130 j)
  rw [v, ← mul_assoc, ← Matrix.map_mul, i', Matrix.map_one _ (map_zero _) (map_one _), one_mul, Matrix.map_mul, mul_assoc] at this
  change aux_sym_6440 e.s.w (Y'.map (aux_sym_822 e e.ι) * ((e.Φ b φ').map (aux_sym_822 e (e.ι.comp ζ)) * Ψ)) at this
  rw [mul_eq_one_comm.1 j, mul_one] at this
  exact ⟨b, aux_sym_9404, ζ, φ', E', o', f', h_step_33610, (H.ty 3 b aux_sym_9404 φ' f' _ _ Y' t').2 ((aux_iff_lem_355 e).2 fun i k l => inj _ (this i k l))⟩

omit H aux_sym_9701
theorem aux_sym_484 (aux_sym_9957 : aux_sym_4504.auxDef_8135) (aux_sym_7314 : aux_sym_4504.auxDef_6781) (lv : F.aux_sym_3085) (c2 : F.aux_sym_2246) (m0 : aux_sym_2902.aux_sym_67) (aux_sym_1524 : detNormAevalDef) (ok : aux_sym_4504.ringHomDef_31) (ty : aux_sym_4504.aux_sym_1345)
    (nat : aux_sym_4504.auxDef_9725) (fb : aux_sym_4504.aux_sym_10213) (aux_sym_7426 : aux_sym_4504.AuxNs2885) : auxDef_11381 := fun D C g S => (aux_sym_265 aux_sym_9957 aux_sym_7314 c2 ok ty nat fb aux_sym_7426 D C g S).imp
  fun _ h => ⟨h.1, fun p _ e s l x δ R x' u mk => by
  have H := h.2 p e s l
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 e.v.hp.1.ne_zero
  obtain ⟨c, aux_sym_9701, ξ, E, o⟩ := e.fld_1150.cover 1 x p.coprime_one_left R.1
  obtain ⟨ξ, G, rfl, t, fl⟩ := eq_of_ring_hom_lem_148 H aux_sym_9701 aux_sym_1524 R o
  obtain ⟨b, aux_sym_9404, ζ, φ, E', o', f, h_step_33610, cm⟩ := aux_sym_5134 H aux_sym_9701 o t fl
  obtain ⟨γ, hγ, fr, E₁, E₂, o₁, o₂, eq⟩ := e.fld_1150.ord b aux_sym_9404 φ f h_step_33610 _ x E' o'
  obtain ⟨i, θ, co, -⟩ := e.fld_1150.fn 3 b aux_sym_9404
  obtain ⟨j, hδ⟩ := e.aux_sym_9828.aux_sym_7902.1
  replace hδ := aux_lem_5129 hδ (aux_lem_11085 lv hγ)
  change aux_sym_10430 D D _ (e.δ * AuxNs6498.aux_sym_3395 γ.1) at hδ
  generalize e.δ * AuxNs6498.aux_sym_3395 γ.1 = α at fr o₂ eq hδ
  have aux_sym_4950 : e.w.auxDef_8896 e.v.σ := fun y h => (aux_lem_219 e).2 ((e.v.fr y).2 ((e.aux_sym_3482 y).1 h))
  obtain ⟨r, aux_sym_6612, hr⟩ := ((C.ex 3 _ three_pos dvd_rfl (e.aux_sym_9828.fix _ (.inl aux_sym_4950)).1).2 _ _ _ mk (C.wf _ _ _ _ mk).2.2.1).2.2
  obtain ⟨c1, aux_sym_1323⟩ := co _ _ _ o₁
  obtain ⟨c2, aux_sym_1492⟩ := co _ _ _ o₂
  obtain ⟨γ', hγ', rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ c2.1 _ (C.wf _ _ _ _ mk).2.1).1
    ⟨r * e.v.σ (C.θ 3 x i) / C.θ 3 (aux_sym_79 α x) i, div_ne_zero (mul_ne_zero aux_sym_6612 ((_root_.map_ne_zero _).2 c1.2.1)) c2.2.1, hr.trans (_root_.funext fun k => by
      have := (aux_sym_1492 k).symm.trans (((congrArg (aux_sym_822 e e.ι) (DFunLike.congr_fun cm (θ k))).symm.trans (e.hK.1 _)).trans (congrArg e.v.σ (aux_sym_1323 k)))
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc, this, map_div₀, mul_assoc,
        mul_div_cancel₀ _ ((_root_.map_ne_zero _).2 c1.2.1)])⟩
  refine ⟨aux_sym_5088 γ' * α, ⟨j, by simpa only [one_mul, mul_one] using aux_lem_5129 (aux_lem_11085 lv hγ') hδ⟩, (aux_lem_12298 _ _).trans aux_eq_lem_2869,
    fun M _ aux_sym_3979 => ?_, fun d β cd hβ hx z k a z0 hz ha => ?_⟩
  · obtain ⟨γ₁, h₁, sp, ⟨n, A, ev⟩, -⟩ := fr _ _ u aux_sym_4950 mk M 0 aux_sym_3979
    have lc := (((e.aux_sym_9828.aux_sym_8097 M 0 aux_sym_3979).1 _ _ ⟨_, sp.choose_spec.2.1, sp.choose_spec.2.1, fun _ _ _ => by
      rw [sub_self, map_zero]; exact zero_lt_one⟩).2 (γ₁ * γ'⁻¹) (mul_mem h₁ (inv_mem hγ')) (by
        rwa [← aux_sym_122.aux_sym_10662, inv_mul_cancel_right])).1
    choose B hB using (((lv D _).1 _).1 (inv_mem lc)).2
    refine aux_lem_18997 (dvd_mul_left M 3) ((C.wf _ _ _ _ mk).2.2.2.1 M _ (by omega) (dvd_mul_left M 3))
      ⟨n, (γ₁ * γ'⁻¹)⁻¹.1 * A + p ^ n • (of B * u (3 * M)), ?_⟩
    have w : aux_sym_5088 (γ₁ * γ'⁻¹)⁻¹ - 1 = ((3 * M : ℕ) : ℚ) • aux_sym_7836.aux_sym_3395 (of B) := Matrix.ext fun i k => by
      simpa [aux_sym_5088, aux_sym_7836.aux_sym_3395, one_apply] using congrArg (Int.cast : ℤ → ℚ) (hB i k)
    have w' : aux_sym_5088 γ' = aux_sym_5088 (γ₁ * γ'⁻¹)⁻¹ * aux_sym_5088 γ₁ := (congrArg aux_sym_5088 (by group)).trans (aux_eq_lem_4990 _ _)
    change (p : ℚ) ^ n • (aux_sym_5088 γ₁ * α - aux_sym_7836.aux_sym_3395 (u (3 * M))) = _ • aux_sym_7836.aux_sym_3395 A at ev
    rw [aux_eq_lem_10967 (_ + _), map_add, map_nsmul, map_mul, map_mul, ← aux_eq_lem_10967 A, ← aux_eq_lem_10967 (of B), ← aux_eq_lem_10967 (u _), smul_add, ← mul_smul_comm,
      ← ev, smul_comm, ← smul_mul_assoc, ← w, w', ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, mul_smul_comm, ← smul_add]
    exact congrArg _ (by change _ = aux_sym_5088 _ * _ + _; noncomm_ring)
  have F := (b.fr _ _ _ o₁).2.1
  by_cases aux_sym_7014 : E₁ *ᵥ z = 0
  · have cp := (F.2.2.1 z).1 aux_sym_7014
    obtain rfl : k = 0 := Int.cast_eq_zero.1 ((smul_eq_zero.1 (hz.symm.trans (by
      rw [aux_sym_8511, smul_mulVec]; exact smul_eq_zero_of_right _ (cp x c1.1)))).resolve_right z0)
    obtain ⟨γ₁, h₁, -, -, off⟩ := fr _ _ u aux_sym_4950 mk 1 1 p.coprime_one_left
    obtain ⟨-, -, B', -, aux_sym_6562, -, aux_sym_9054⟩ := aux_lem_5129 hβ (aux_lem_11085 lv (mul_mem hγ' (inv_mem h₁)))
    rw [mul_one] at aux_sym_9054
    obtain ⟨u', wf, -⟩ := (m0 D (aux_sym_2902.auxDef_13783 C) _ _ _ u mk).1
    choose Z aux_sym_5944 using (wf.inv p e.v.hp.1.pos).1
    obtain ⟨s, i, s1, s2⟩ := aux_sym_168 e.v z0
    choose y hy aux_sym_5223 using off (s • z) (fun i => (e.aux_sym_3482 _).2 (s2 i)) fun y h => by rw [mulVec_smul, cp y h, smul_zero]
    replace ha : aux_decl_38 (β * aux_sym_5088 (γ' * γ₁⁻¹)) *ᵥ aux_decl_38 (aux_sym_5088 γ₁ * α) *ᵥ (s • z) = a • s • z := by
      rw [mulVec_mulVec, ← aux_eq_lem_12289, mul_assoc, ← mul_assoc _ (aux_sym_5088 γ₁), show aux_sym_5088 (γ' * γ₁⁻¹) * aux_sym_5088 γ₁ = aux_sym_5088 γ' from
        (aux_eq_lem_4990 _ _).symm.trans (congrArg aux_sym_5088 (inv_mul_cancel_right γ' γ₁)), mulVec_smul, ha, smul_comm]
    generalize s • z = z at s1 s2 aux_sym_5223 ha
    have aux_sym_10448 : ∀ {y : ℂ}, e.v.ν y ≤ 1 → e.v.ν (p * y) < 1 := fun h =>
      (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) (aux_lem_102 _) h)
    have aux_sym_3724 : ∀ i, e.v.ν ((aux_decl_38 (aux_sym_5088 γ₁ * α) *ᵥ z) i - (aux_decl_38 (AuxNs6498.aux_sym_3395 (u p)) *ᵥ z) i) < 1 := fun i => by
      have := aux_sym_5223 i
      simp only [pow_one] at this
      rw [← Pi.sub_apply, ← sub_mulVec, ← Matrix.map_sub _ Rat.cast_sub]
      exact (congrArg e.v.ν this).trans_lt (aux_sym_10448 ((e.aux_sym_3482 _).1 (hy i)))
    have le : ∀ {U}, aux_sym_8743 e.v U → ∀ {z : aux_sym_3583 D.n ℂ}, (∀ i, e.v.ν (z i) ≤ 1) → ∀ i, e.v.ν ((U *ᵥ z) i) ≤ 1 := fun h _ k i =>
      le_of_forall_gt fun r l => h.aux_sym_192 (one_pos.trans l) (fun j => (k j).trans_lt l) i
    have a1 := le (of_coprime_lem_8 cd fun i j => (aux_sym_9054 i j).1) (fun i => sub_add_cancel _ ((aux_decl_38 (AuxNs6498.aux_sym_3395 (u p)) *ᵥ z) i) ▸
      (e.v.aux_sym_2268 _ _).trans (max_le (aux_sym_3724 i).le (le (aux_lem_22876 _) s2 i))) i
    rw [ha, Pi.smul_apply, s1, smul_eq_mul, mul_one] at a1
    refine a1.eq_of_not_lt fun l => ?_
    have a2 := (of_coprime_lem_8 cd fun i j => (aux_sym_9054 j i).2).aux_sym_192 one_pos (z := a • z) fun i =>
      (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) l (s2 i))
    rw [← ha, mulVec_mulVec, ← aux_eq_lem_12289, aux_sym_6562, aux_eq_lem_8533, one_mulVec] at a2
    have a3 := Top.AuxNs6648.aux_lt_lem_264 e.v.aux_sym_2268 ((aux_lem_22876 (u' p)).aux_sym_192 one_pos (fun i => sub_sub_cancel _ ((aux_decl_38 (AuxNs6498.aux_sym_3395 (u p)) *ᵥ z) i) ▸
      Top.AuxNs6648.aux_lt_lem_264 e.v.aux_sym_2268 (a2 i) (aux_sym_3724 i)) i) (aux_sym_10448 (le (aux_lem_22876 (of Z)) s2 i))
    rw [mulVec_mulVec, show aux_decl_38 (AuxNs6498.aux_sym_3395 (u' p)) * aux_decl_38 (AuxNs6498.aux_sym_3395 (u p)) = (p : ℂ) • aux_decl_38 (AuxNs6498.aux_sym_3395 (of Z)) + 1 from
      eq_add_of_sub_eq (Matrix.ext fun i k => by simpa [mul_apply, one_apply] using congrArg (Int.cast : ℤ → ℂ) (aux_sym_5944 i k)),
      add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, s1, map_one] at a3
    exact a3.false
  obtain ⟨-, -, -, -, -, -, -, K, -, -, -, -, aux_sym_8570, eK⟩ := aux_sym_105 H aux_sym_9404 aux_sym_9404 ((mul_one d).symm ▸ cd) (aux_lem_5129 hβ (aux_lem_11085 lv hγ')) o₂
    (by rw [aux_lem_12298, aux_eq_lem_2869, hx]; exact o₁)
  obtain ⟨-, -, h, hΦ⟩ := (e.fld_1150.phi 3 b aux_sym_9404).2.2 φ f
  have aux_sym_3847 : (e.Φ b φ).map (aux_sym_822 e (e.ι.comp ζ)) = diagonal (fun c => (p : ℂ) ^ (2 - e.s.w c : ℕ)) * h.1.map (aux_sym_822 e (e.ι.comp ζ)) := by
    rw [hΦ, Matrix.map_mul, diagonal_map (map_zero _)]; simp only [map_pow, map_natCast]
  have aux_sym_6520 := aux_sym_6440.map (f := aux_sym_822 e (e.ι.comp ζ)) h_step_33610 (map_zero _)
  have aux_sym_6347 := aux_lem_32239 (e.ι.comp ζ) h.isUnit fun i j l => (mul_eq_zero.1 ((diagonal_mul _ _ i j).symm.trans
    ((congrFun (congrFun aux_sym_3847 i) j).symm.trans (aux_sym_6520 i j l)))).resolve_left (pow_ne_zero _ p0)
  have ev : (K * (e.Φ b φ).map (aux_sym_822 e (e.ι.comp ζ))) *ᵥ E₁ *ᵥ z = (p * a) • E₁ *ᵥ z := by
    rw [mulVec_mulVec, Matrix.mul_assoc, ← show _ = (e.Φ b φ).map (aux_sym_822 e (e.ι.comp ζ)) * E₁ from eq, Matrix.mul_smul,
      ← Matrix.mul_assoc, ← eK, Matrix.mul_assoc, ← aux_eq_lem_12289, mul_assoc, smul_mulVec, ← mulVec_mulVec, ha, mulVec_smul, smul_smul]
  have aux_sym_8600 := aux_lem_613 F z
  rw [hz, mulVec_smul] at aux_sym_8600
  have aux_sym_8744 := aux_sym_5325 F c1.1 (e.hH.2.1 ▸ e.hH.1.aux_sym_9261)
  generalize E₁ *ᵥ z = y at aux_sym_7014 ev aux_sym_8600
  obtain ⟨i, hi, aux_sym_6281⟩ := exists_min_image (univ.filter fun i => y i ≠ 0) e.s.w ((Function.ne_iff.1 aux_sym_7014).imp fun i h =>
    mem_filter.2 ⟨mem_univ _, h⟩)
  replace hi := (mem_filter.1 hi).2
  let q := Equiv.refl {a // e.s.w a = e.s.w i}
  have aux_sym_3129 : ∀ c, e.s.w c < e.s.w i → y c = 0 := fun c l => by_contra fun z => (aux_sym_6281 c (mem_filter.2 ⟨mem_univ _, z⟩)).not_gt l
  have aux_sym_5336 := congrFun (aux_eq_lem_15620 q aux_sym_8744.aux_sym_4638 aux_sym_3129) ⟨i, rfl⟩
  rw [aux_sym_8744.aux_sym_7739, aux_sym_8600, smul_mulVec, one_mulVec] at aux_sym_5336
  obtain rfl : 1 - ((e.s.w i : ℕ) : ℤ) = k := by exact_mod_cast mul_right_cancel₀ hi aux_sym_5336
  have aux_sym_5555 := aux_eq_lem_15620 q (aux_sym_8570.1.mul aux_sym_6520) aux_sym_3129
  rw [ev, aux_sym_7797 q aux_sym_8570.1 aux_sym_6520, show aux_sym_7739 q ((e.Φ b φ).map (aux_sym_822 e (e.ι.comp ζ))) = (p : ℂ) ^ (2 - e.s.w i : ℕ) •
    aux_sym_7739 q (h.1.map (aux_sym_822 e (e.ι.comp ζ))) from Matrix.ext fun a c => (congrFun (congrFun aux_sym_3847 a) c).trans
      ((diagonal_mul _ _ _ _).trans (by rw [a.2]; rfl)), mul_smul_comm, ← aux_sym_7797 q aux_sym_8570.1 aux_sym_6347.1, smul_mulVec,
    ← eq_inv_smul_iff₀ (pow_ne_zero _ p0)] at aux_sym_5555
  have aux_sym_3657 := (aux_sym_8570.mul aux_sym_6347).aux_sym_7358 q _ _ (fun z => hi (congrFun z ⟨i, rfl⟩)) (aux_sym_5555.trans (smul_smul _ (p * a) _))
  have ρ := (e.v.ν.pos p0).ne'
  rw [map_mul, map_inv₀, map_pow, map_mul, inv_mul_eq_one₀ (pow_ne_zero _ ρ)] at aux_sym_3657
  refine mul_left_cancel₀ ρ (aux_sym_3657.symm.trans ?_)
  rw [← zpow_one_add₀ ρ, ← zpow_natCast]
  exact congrArg _ (by omega)⟩

end aux_sym_6671.AuxNs5964
