import Proofs.MvPolynomial.MvpolyMatrixFinrank23
import Proofs.Matrix.MatrixRingHomComplex12
import Proofs.Matrix.MatrixLinearMapComplexLe4

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.N
open Matrix aux_sym_6671 AuxNs6218
variable {g r : ℕ} {B : AuxNs6218 g}

theorem aux_le_lem_9379 (a : AuxStruct182) (b : AuxStruct44) (P : aux_sym_5527 B.E.n) {c : ℝ} (hc : 0 < c) : ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ∀ (N : ℕ) (l : B.L r) p, 1 ≤ N →
    aux_sym_2832.auxDef_12497 c p.1 → B.E.aux_sym_22 P c (B.aux_decl_311 p) → aux_sym_7570 l p → aux_sym_1601 l N → ∃ v, AuxStruct249 l (C * N ^ (e + 2)) v := by
  obtain ⟨e, ms⟩ := a.l.fld_1740 g r c hc
  obtain ⟨C, aux_sym_2767⟩ := b.aux_sym_1650 B.E P c hc
  have c1 : (1 : ℝ) ≤ 3 ^ e := one_le_pow₀ (by norm_num)
  refine ⟨3 ^ e + |C|, e, le_add_of_le_of_nonneg c1 (abs_nonneg C), fun N l p n1 h1 h2 h3 ⟨h4, N', h5, aux_sym_10106⟩ => ?_⟩
  obtain ⟨H, L, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := ms _ _ N h1 h3.1 h4
  obtain ⟨v, v1, v2⟩ := aux_sym_2767 _ _ N' h2 (aux_sym_8411.aux_lem_13982 h3.2) aux_sym_10106
  have aux_sym_6544 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 n1
  have y : ∀ z : ℤ, |z| ≤ (N + 2) ^ e → |(z : ℝ)| ≤ (3 ^ e + |C|) * N ^ (e + 2) := fun z h =>
    le_trans (by exact_mod_cast h) (((pow_le_pow_left₀ (by positivity) (show (N : ℝ) + 2 ≤ 3 * N by linarith) e).trans_eq
      (mul_pow _ _ _)).trans (mul_le_mul (le_add_of_nonneg_right (abs_nonneg C)) (pow_le_pow_right₀ aux_sym_6544 le_self_add)
        (by positivity) (by positivity)))
  exact ⟨Sum.elim (fun x => H x.1 x.2.1 x.2.2) fun x => v x.1 x.2, Sum.rec (fun x => y _ (aux_sym_8407 _ _ _).1) fun x => (v1 _ _).trans
    (mul_le_mul ((le_abs_self C).trans (le_add_of_nonneg_left (by positivity))) ((pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.2 h5) 2).trans (pow_le_pow_right₀ aux_sym_6544 le_add_self)) (by positivity) (by positivity)),
    (congrArg (Submodule.span ℂ <| Set.range ·) (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans aux_sym_6691.symm,
    ⟨L, fun k i j => y _ (aux_sym_8407 k i j).2, aux_sym_5404⟩, N', aux_sym_10106.1, v2⟩

theorem aux_lem_7010 (a : AuxStruct182) (b : AuxStruct44) (l1 : finrankDef_40) (aux_sym_1247 : convexMvpolyDetDef) : mvpolyComplexDistDef_6 := fun g r B M δ κ β _ _ θ 𝒯 P 𝔠 c ε hM h3 hθ hc hε => by
  obtain ⟨C₁, e, c1, hd⟩ := aux_le_lem_9379 (r := r) a b P hc
  obtain ⟨n, _, 𝔊, g1, g2⟩ := aux_decl_61 (g := g) (r := r) a.G.aux_sym_7565 a.G.aux_sym_5950 hM hc
  obtain ⟨n', _, h_step_50903, aux_sym_8244, aux_sym_10718⟩ := aux_mem_lem_2485 b.aut b.aux_sym_1032 hM b.slice b.aux_sym_2926 b.aux_sym_5452 h3 hθ 𝔠
  obtain ⟨m, hm⟩ : ∃ m, ∀ U (T : aux_sym_9078.aux_sym_3628 (g + r)), aux_sym_2832.aux_sym_5170 U T < m ∧ aux_sym_2832.aux_sym_10299 U T < m := ⟨_ + _ + 1, fun U T =>
    ⟨Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_self_add), Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_add_self)⟩⟩
  obtain ⟨C, hC⟩ := AuxNs5826.AuxNs334 (fun i : (n × n') × Fin m × Fin m => aux_sym_4293 (β := β) (δ := δ) a b (aux_decl_351 b.aut b.aux_sym_1032 (g1 i.1.1) (aux_sym_8244 i.1.2) hc)
    hc (show 0 < ε / (e + 2 : ℕ) by positivity) (i.2.1, i.2.2)) (h_step_50903 := {q | aux_sym_22 P 𝔠 c q.1}) fun q h =>
      let ⟨i, u⟩ := g2 _ h.1
      let ⟨j, w⟩ := aux_sym_10718 _ h.2.1
      ⟨((i, j), ⟨_, (hm _ _).1⟩, ⟨_, (hm _ _).2⟩), ⟨u, w, h.1⟩, rfl⟩
  refine ⟨C * C₁ ^ (ε / (e + 2 : ℕ)), fun N F l f n1 hf hF hcard => ?_⟩
  obtain ⟨_, hp, p', hp', Y, v, q, x, d, r1, r2, aux_sym_1252, rfl, aux_sym_8663, aux_sym_1726, aux_sym_9842, aux_sym_6830⟩ := hC ⟨f, hf⟩ (C₁ * N ^ (e + 2)) F l
    (one_le_mul_of_one_le_of_one_le c1 (one_le_pow₀ (Nat.one_le_cast.2 n1))) (fun p m =>
      let ⟨u1, aux_sym_8753, aux_sym_10939, u4⟩ := hF p m
      ⟨u1, u4, u1.1, aux_sym_8753, hd N _ p n1 u1.1 u1.2.2 aux_sym_8753 aux_sym_10939⟩) (by
      rwa [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg,
        mul_div_cancel₀ _ (by positivity), ← mul_assoc])
  obtain ⟨t1, t2⟩ := complex_dist_mem_lem_11 a b l1 aux_sym_1247 r1 r2 aux_sym_1252 aux_sym_8663 aux_sym_1726 aux_sym_9842 fun t m => (aux_sym_6830 t m).2
  exact ⟨_, hp, p', hp', ((((l1 g r B).2 _ _).1 (hF p' hp').2.1).2 _).2 (((((l1 g r B).2 _ _).1 r2).2 _).1 t1), x, aux_sym_1252, rfl,
    fun t m => (aux_sym_6830 t m).1, t2⟩

end AuxNs1671.N
